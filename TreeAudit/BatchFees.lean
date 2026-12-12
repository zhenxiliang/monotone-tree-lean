import TreeAudit.BatchPlan
import TreeAudit.SmallHall

/-! The variable terminal moment and all group payments for one batch
recipe. The terminal price keeps the full count of available centers. -/
namespace TreeAudit.Batch.Recipe
open Finset Route
noncomputable section
variable {r : Recipe} (v : r.Valid) {i t l : ℕ}

include v in
theorem gain_pos (hi : i ≤ r.h) : 0 < r.gain i := by
  have ht : r.target i ≤ r.h := max_le hi (Nat.sub_le _ _)
  have lower : r.T ≤ r.target i := le_max_right _ _
  have s := v.upos _ lower ht
  rw [amount,target,max_eq_left lower] at s
  exact div_pos (Nat.cast_pos.mpr s) (Nat.cast_pos.mpr v.qpos)

include v in
theorem price_pos (hi : i ≤ r.h) : 0 < r.price i := by
  have hC : (0:ℝ) < r.n.choose i := Nat.cast_pos.mpr (Nat.choose_pos (hi.trans v.hlt.le))
  have hh := v.H_pos
  have hu := gain_pos v hi
  unfold price FlatHall.price
  split_ifs <;> positivity

theorem ceiling (hi : i ≤ r.h) : (rule v i).ceiling (r.n-i) = r.H := by
  have pos : (0:ℝ) < (r.n-i:ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hi.trans_lt v.hlt))
  have h := v.H_pos
  rw [Rule.ceiling,room v hi]
  field_simp

theorem level_limit (hi : i ≤ r.h) :
    (rule v i).limit (r.n-i) = (((r.n-i:ℕ):ℝ) - (r.slack i:ℝ)*r.H)/2 := by
  have g : (0:ℝ) < (r.n-i:ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hi.trans_lt v.hlt))
  have H := v.H_pos
  have amp := (rule v i).amp_pos
  have pos := sub_pos.mpr (rule v i).slack_lt
  rw [Rule.limit,div_eq_iff (by positivity)]
  rw [Rule.amp,room v hi,sl]
  rw [room v hi,sl] at pos
  rw [←mul_div_assoc,←mul_div_assoc,eq_div_iff pos.ne']
  field_simp
  ring

theorem demand_min (lo : r.start ≤ i) (hi : i < r.h) :
    (((r.n-i:ℕ):ℝ)-(r.slack i:ℝ)*r.H)/2 ≤ (rule v i).demand (r.n-i) (r.len i) := by
  let s := rule v i
  let y := Clipping.rank (r.len i) s.last ⌈s.room⌉₊
  have hy : s.slack < (y:ℝ) := by
    have hs := s.slack_lt.trans_le (Nat.le_ceil s.room)
    rw [show y = Clipping.rank (r.len i) s.last ⌈s.room⌉₊ from rfl,
      Clipping.rank,if_pos (last v lo).symm]
    exact hs.trans_le (by exact_mod_cast le_max_right _ _)
  rw [←level_limit v hi.le]
  change s.limit (r.n-i) ≤ s.limit (r.n-i)*(y:ℝ)/((y:ℝ)-s.slack)
  rw [le_div_iff₀ (sub_pos.mpr hy)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ s.slack_nn)
    (s.limit_pos (Nat.sub_pos_of_lt (hi.trans v.hlt))).le

theorem witness_fee (lo : r.start ≤ i) (hi : i < r.h) :
    r.price i ≤ Route.price (rule v i) (r.n-i) i 1 (r.len i) (r.gain i) := by
  have len := len_pos hi
  have hH := v.H_pos
  have hU := gain_pos v hi.le
  have dem := demand_min v lo hi
  have ht := ceiling v hi.le
  rw [price,if_neg hi.ne]
  unfold Route.price
  simp only [places,ne_eq,not_true_eq_false,and_false,if_false,Nat.cast_one,div_one,one_mul]
  by_cases one : r.len i = 1
  · have h := Nat.lt_floor_add_one ((rule v i).demand (r.n-i) 1/r.H)
    simp only [one,if_true,limitWeight,quota,show ¬2≤(1:ℕ) by omega,if_false,
      mul_one,div_one,ht]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hU])
    apply le_trans _ h.le
    rw [slack,one,Nat.sub_self,Nat.cast_zero,zero_mul,sub_zero] at dem
    rw [demand,←div_div]
    exact div_le_div_of_nonneg_right dem hH.le
  · simp only [if_neg one,limitWeight,quota,if_pos (show 2 ≤ r.len i by omega),ht]
    apply Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (mul_pos hU hH).le)
    apply div_le_div_of_nonneg_right _ hH.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right dem _) (Nat.cast_nonneg _)

def fees (v : r.Valid) : Fees (plan v) where
  moment := fun t _ => r.gain t
  divisor := fun t _ => r.price t
  amount := fun _ _ hi _ _ => gain_pos v hi
  positive := fun _ _ hi _ _ => price_pos v hi
  witness := by
    intro t _ hi l hl _
    change t < r.h at hi
    rcases lt_or_ge t r.start with h|h
    · rw [lengths_before v h] at hl
      simp at hl
    · rw [lengths_active v h hi.le,mem_singleton] at hl
      subst l
      exact witness_fee v h hi
  shadow := by
    intro t _ _ hrep x hx
    have e : t=r.h := of_decide_eq_true hrep
    subst t
    rw [show decide (r.h=(plan v).stop)=true by simp [plan]] at hx ⊢
    rw [price,if_pos rfl]
    exact SmallHall.fee v.size v.gap v.cap1 v.capacity v.finalU hx

end
end TreeAudit.Batch.Recipe

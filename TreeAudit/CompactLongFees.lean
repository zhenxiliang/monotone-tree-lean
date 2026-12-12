import TreeAudit.CompactLongPlan
import TreeAudit.CompactHall

/-! Explicit prices and moments for all 700 ≤ d ≤ 1,009. -/
namespace TreeAudit.CompactLongPlan
open Finset Route CompactPathScale CompactLongShape CompactAsymptotic
noncomputable section
variable {n d j i l : ℕ}

def moment (n l : ℕ) : ℝ :=
  if l=0 then 33/(n:ℝ) else if l=1 then 350 else if l=3 then 19 else if l=5 then 5 else 18/10

def fee (n i l : ℕ) : ℝ :=
  if l=0 then (n.choose i:ℝ)/10 * FlatHall.price n i (14/10) (moment n l)
  else if l=1 then (1+moment n l) ^ (((n:ℝ)-i)/(2*H))
  else (1+moment n l*H) ^ (CompactBudgets.B n i l / H)

theorem moment_pos (hn : 0 < n) (l : ℕ) : 0 < moment n l := by unfold moment;split_ifs <;> positivity
theorem fee_pos (hn : 0<n) (i l : ℕ) (hi : i ≤ n) : 0 < fee n i l := by
  have ci : 0 < (n.choose i:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have p := moment_pos hn l
  have h : 0 < H := by norm_num [H]
  unfold fee FlatHall.price; split_ifs <;> positivity

variable (v : Valid n d j)

theorem real_g (hi : i ≤ n) : ((n-i:ℕ):ℝ) = (n:ℝ)-i := Nat.cast_sub hi

include v in
theorem g_pos (hi : i ≤ d) : 0 < ((n-i:ℕ):ℝ) :=
  Nat.cast_pos.mpr (by have := v.gap hi;omega)

theorem height (hi : i ≤ d) : (rule v i).ceiling (n-i) = H := by
  have h : 0 < H := by norm_num [H]
  have g := g_pos v hi
  rw [Rule.ceiling,room v hi]; field_simp

theorem level_limit (hi : i ≤ d) :
    (rule v i).limit (n-i) = ((n:ℝ)-i-slack d i*H)/2 := by
  have h : 0 < H := by norm_num [H]
  have g := g_pos v hi
  have amt := (rule v i).amp_pos
  have val := sub_pos.mpr (rule v i).slack_lt
  rw [Rule.limit,div_eq_iff (by positivity)]
  rw [Rule.amp,room v hi,show (rule v i).slack=slack d i from rfl]
  rw [room v hi, show (rule v i).slack=slack d i from rfl] at val
  rw [← real_g (Nat.le_of_lt (hi.trans_lt v.hlt))]
  rw [← mul_div_assoc,← mul_div_assoc,eq_div_iff val.ne']
  field_simp
  ring

theorem demand_min (hi : i ≤ d) (hl : l=slots n d i) :
    ((n:ℝ)-i-slack d i*H)/2 ≤ (rule v i).demand (n-i) l := by
  let r := rule v i
  let y := Clipping.rank l r.last ⌈r.room⌉₊
  have hy : (r.slack:ℝ) < y := by
    have hh := (rule v i).slack_lt.trans_le (Nat.le_ceil (rule v i).room)
    rw [show y=Clipping.rank l (slots n d i) ⌈(rule v i).room⌉₊ from rfl,Clipping.rank]
    rw [if_pos hl]
    exact hh.trans_le (by exact_mod_cast le_max_right _ _)
  rw [← level_limit v hi]
  change r.limit (n-i) ≤ r.limit (n-i)*(y:ℝ)/((y:ℝ)-r.slack)
  rw [le_div_iff₀ (sub_pos.mpr hy)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ r.slack_nn)
    (r.limit_pos (Nat.sub_pos_of_lt (hi.trans_lt v.hlt))).le

theorem witness_fee (ht : t₀ n ≤ i) (hi : i<d-1) (hl : l=slots n d i) :
    fee n i l ≤ price (rule v i) (n-i) i 1 l (moment n l) := by
  have h0 := (last_iff hi ht).1
  have hp : 0 < l := by omega
  have hl' : slack d i+1 = (l:ℝ) := hl.symm ▸ (last_iff hi ht).2
  have hH : 0 < H := by norm_num [H]
  have hU := moment_pos (show 0<n by have := v.size;omega) l
  have dem := demand_min v (show i≤d by omega) hl
  have Hth := height v (show i≤d by omega)
  unfold price
  simp only [places,ne_eq,not_true_eq_false,and_false,if_false,Nat.cast_one,div_one,one_mul]
  rw [fee,if_neg hp.ne']
  by_cases one : l=1
  · subst one
    have h := Nat.lt_floor_add_one ((rule v i).demand (n-i) 1/H)
    simp only [if_true,limitWeight,quota,show ¬2≤(1:ℕ) by omega,if_false,Hth,
      mul_one,div_one]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hU])
    apply le_trans _ h.le
    rw [Nat.cast_one] at hl'
    rw [show slack d i = 0 by linarith] at dem
    rw [zero_mul,sub_zero] at dem
    rw [← div_div]
    exact div_le_div_of_nonneg_right dem hH.le
  · simp only [if_neg one,limitWeight,quota, if_pos (show 2≤l by omega),Hth]
    apply Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (mul_pos hU hH).le)
    apply div_le_div_of_nonneg_right _ hH.le
    unfold CompactBudgets.B
    rw [show (l:ℝ)-1=slack d i by linarith,show CompactBudgets.H = H from rfl]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right dem _) (Nat.cast_nonneg _)

def fees (v : Valid n d j) : Fees (plan v) where
  moment := fun _ l => moment n l
  divisor := fee n
  amount := fun _ _ _ l _ => moment_pos (by have := v.size;omega) _
  positive := fun i _ hi l _ => fee_pos (by have := v.size;omega) _ _
    (by change i ≤ d-1 at hi; have := v.hlt;omega)
  witness := by
    intro i _ hi l hl hpos
    rcases classify v hi.le hl with ⟨_,rfl⟩ | ⟨ht,hlt,he⟩
    · omega
    exact witness_fee v ht hlt he
  shadow := by
    intro i _ _ hrep x hx
    have e : i=d-1 := of_decide_eq_true hrep
    subst i
    rw [show decide (d-1=(plan v).stop) = true by simp [plan]] at hx ⊢
    have hk : 14/10 ≤ (G n (d-1+1):ℝ)/(n.choose (d-1+1):ℝ) := by
      rw [Nat.sub_add_cancel (by have := v.large;omega)]
      exact v.capacity
    exact CompactHall.fee v.size (by have := v.hi;omega)
      hk hx

end
end TreeAudit.CompactLongPlan

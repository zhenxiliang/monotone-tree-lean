import TreeAudit.BatchBase

/-! Instantiate the actual monotone-tree route. Before the first test
there is automatic room for every row. Every later layer has exactly
one tested length, including the terminal Hall test at length zero. -/
namespace TreeAudit.Batch.Recipe
open Finset Route
noncomputable section
variable {r : Recipe} (v : r.Valid) {i t : ℕ}

namespace Valid
include v

theorem gmin : 86 ≤ r.g := by have := v.size;have := v.gap;omega

theorem hlt : r.h < r.n := by have := v.gmin;unfold g at this;omega

theorem start_pos : 0 < r.start := by unfold start;have := v.size;omega

theorem start_le : r.start ≤ r.h :=
  v.low.trans (Nat.sub_le _ _)

theorem H_pos : 0 < r.H := by
  have x : 0 < r.g := by have := v.gmin;omega
  unfold H;positivity

theorem H_le : r.H ≤ 4/3 := by
  unfold H
  have x : (0:ℝ)<r.g := Nat.cast_pos.mpr (by have := v.gmin;omega)
  rw [div_le_div_iff₀ x (by norm_num)]
  exact_mod_cast (show (r.g+r.L)*3 ≤ 4*r.g by have := v.small;omega)

theorem room_large (hi : i ≤ r.h) : 14 < ((r.n-i:ℕ):ℝ) / r.H := by
  rw [lt_div_iff₀ v.H_pos]
  have h : (86:ℝ) ≤ (r.n-i:ℕ) := by
    have e := v.gmin
    unfold g at e
    exact_mod_cast (show 86≤r.n-i by omega)
  linarith only [h,v.H_le]

end Valid

theorem len_pos (hi : t < r.h) : 0 < r.len t := by
  unfold len;split_ifs <;> omega

theorem len_small (r : Recipe) (t : ℕ) : r.len t ≤ 15 := by
  unfold len;split_ifs <;> omega

theorem slack_small (r : Recipe) (t : ℕ) : (r.slack t:ℝ) ≤ 14 := by
  unfold slack
  exact_mod_cast (show r.len t-1 ≤ 14 by have := len_small r t;omega)

def rule (v : r.Valid) (i : ℕ) : Rule where
  room := if i ≤ r.h then ((r.n-i:ℕ):ℝ)/r.H else 15
  slack := (r.slack i:ℝ)
  last := if i < r.start then 0 else r.len i
  slack_nn := Nat.cast_nonneg _
  slack_lt := by
    apply lt_of_le_of_lt (slack_small r i)
    split
    · exact v.room_large (by assumption)
    · norm_num

theorem room (hi : i ≤ r.h) : (rule v i).room = ((r.n-i:ℕ):ℝ)/r.H := if_pos hi

theorem sl (i : ℕ) : (rule v i).slack = (r.slack i:ℝ) := rfl

theorem last (lo : r.start ≤ i) : (rule v i).last = r.len i :=
  if_neg (not_lt.mpr lo)

theorem early (hi : i < r.start) :
    (rule v i).slack = 0 ∧ 2*((i:ℝ)+1) ≤ (rule v i).room := by
  have st := v.low
  unfold T at st
  have q : r.len i = 1 := by unfold len;split_ifs <;> omega
  have hn := v.size
  have high : i ≤ r.h := by omega
  unfold start at hi
  have lt : i ≤ r.n := high.trans v.hlt.le
  have lo : 4*((i:ℝ)+1) ≤ r.n := by exact_mod_cast (show 4*(i+1) ≤ r.n by omega)
  rw [sl,slack,q,room v high,le_div_iff₀ v.H_pos,Nat.cast_sub lt]
  refine ⟨by norm_num,?_⟩
  have h := mul_le_mul_of_nonneg_left v.H_le (by positivity : 0 ≤ 2*((i:ℝ)+1))
  linarith only [h,lo,Nat.cast_nonneg (α:=ℝ) i]

def plan (v : r.Valid) : Plan r.n where
  start := r.j
  stop := r.h
  rule := rule v
  beta := fun _ => 1
  lost := fun _ => 0
  repair := fun i => decide (i=r.h)
  ord := v.fits.le.trans v.start_le
  space := (show 2 ≤ 86 by decide).trans v.gmin
  counts := by intros;norm_num
  plain := by intros;simp
  terminal := by simp
  modes := by
    intro i _ hi
    rcases lt_or_ge i r.start with a|a
    · exact Or.inl (early v a)
    · right
      rw [sl,last v a]
      exact Nat.cast_lt.mpr (Nat.sub_lt (len_pos hi) (by decide))

theorem lengths_before (hi : t < r.start) : lengths (plan v) t = ∅ := by
  have ht := hi.trans_le v.start_le
  simp only [lengths,plan,rule,if_pos hi,if_pos ht,decide_eq_true_eq,
    if_neg ht.ne,empty_union]
  simp

theorem lengths_active (lo : r.start ≤ t) (hi : t ≤ r.h) :
    lengths (plan v) t = {r.len t} := by
  rcases hi.eq_or_lt with eq|h
  · subst t
    simp [lengths,plan,len]
  · simp only [lengths,plan,if_pos h,decide_eq_true_eq,if_neg h.ne,empty_union]
    rw [sl,last v lo,Nat.floor_natCast,slack,Nat.sub_add_cancel (len_pos h),Icc_self]

end
end TreeAudit.Batch.Recipe

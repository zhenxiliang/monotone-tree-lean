import TreeAudit.LineLongShape
import TreeAudit.FlatHall

/-! The three late group lengths and the early single-column regime.
The final layer is handled by FlatHall, not a separate leaf-flow axiom. -/
namespace TreeAudit.LineLongPlan
open Finset Route LinePathScale LineLongShape LineAsymptotic LineBands
noncomputable section

structure Valid (n d j : ℕ) : Prop where
  large : 500 ≤ d
  size : 650 ≤ n
  lo : 768*n < 1000*d
  hi : 1000*d < 771*n
  fits : 20*j ≤ n
  capacity : 1422/1000 ≤ (G n d:ℝ) / (n.choose d:ℝ)

variable {n d j B i l : ℕ}
theorem of_safe (hd : 500 ≤ d) (he : d ≤ 699) (hs : Safe (threshold d+1) j B) :
    Valid (threshold d+1) d j := by
  obtain ⟨lo,hi,sz⟩ := location hd he
  exact ⟨hd,sz,lo,hi,hs.fits,(bounds_real hd he).2.2.2.2.le⟩

namespace Valid
variable (v : Valid n d j)
include v
theorem start : j < t₀ n := by unfold t₀;have := v.fits;have := v.size;omega
theorem pivot : t₀ n + 9 ≤ d := by unfold t₀;have := v.lo;have := v.size;omega
theorem gap (hi : i ≤ d) : 148 ≤ n-i := by have := v.hi;have := v.size;omega
theorem hlt : d<n := by have := v.gap le_rfl;omega
theorem jlt : j<d-1 := by have := v.start;have := v.pivot;omega
end Valid

def slots (n d i : ℕ) :=
  if i < t₀ n then 0 else if d ≤ i+2 then 14 else if d ≤ i+3 then 4 else
    if d ≤ i+8 then 3 else 1

variable (v : Valid n d j)

theorem sl_nonneg (d i : ℕ) : 0 ≤ slack d i := by unfold slack;split_ifs <;> norm_num

theorem sl_small (d i : ℕ) : slack d i ≤ 13 := by unfold slack;split_ifs <;> norm_num

include v in
theorem room_large (hi : i ≤ d) : 13 < ((n-i:ℕ):ℝ)/H := by
  have a : (148:ℝ) ≤ (n-i:ℕ) := by exact_mod_cast v.gap hi
  unfold H; linarith

def rule (v : Valid n d j) (i : ℕ) : Rule where
  room := if i ≤ d then ((n-i:ℕ):ℝ)/H else 14
  slack := slack d i
  last := slots n d i
  slack_nn := sl_nonneg _ _
  slack_lt := by
    split
    · exact (sl_small _ _).trans_lt (room_large v ‹_›)
    · linarith only [sl_small d i]

theorem room (hi : i ≤ d) : (rule v i).room = ((n-i:ℕ):ℝ)/H :=
  if_pos hi

theorem zero_slack (h : i+9≤d) : slack d i=0 := by unfold slack;split_ifs <;> first | rfl | omega

theorem slots_early (h : i+9≤d) (ht : t₀ n ≤ i) : slots n d i=1 := by
  unfold slots;split_ifs <;> omega

theorem last_iff (_h : i < d-1) (ht : t₀ n ≤ i) :
    slots n d i = ⌊slack d i⌋₊+1 ∧ slack d i + 1 = (slots n d i : ℝ) := by
  unfold slots slack
  split_ifs <;> first | omega | norm_num

theorem early_rule (hi : i < t₀ n) :
    (rule v i).slack=0 ∧ 2*((i:ℝ)+1) ≤ (rule v i).room := by
  have hn := v.size
  have ht := v.pivot
  have high : i ≤ n := by unfold t₀ at hi;omega
  have estimate : 7*i ≤ n := by unfold t₀ at hi;omega
  refine ⟨zero_slack (by omega),?_⟩
  rw [room v (by omega),Nat.cast_sub high]
  have hx : 7*(i:ℝ) ≤ n := by exact_mod_cast estimate
  have hy : (650:ℝ) ≤ n := by exact_mod_cast hn
  unfold H;linarith only [hx,hy]

def plan (v : Valid n d j) : Plan n where
  start := j
  stop := d-1
  rule := rule v
  beta := fun _ => 1
  lost := fun _ => 0
  repair := fun i => decide (i=d-1)
  ord := v.jlt.le
  space := by have := v.gap (show d-1≤d by omega);omega
  counts := by intros;norm_num
  plain := by intros; simp
  terminal := by simp
  modes := by
    intro i _ hi
    rcases lt_or_ge i (t₀ n) with early|later
    · exact Or.inl (early_rule v early)
    · right
      change slack d i < (slots n d i:ℝ)
      rw [← (last_iff hi later).2]
      linarith

theorem lengths_before (hi : i < t₀ n) : lengths (plan v) i = ∅ := by
  have ht := v.pivot
  simp only [lengths,plan,rule,slots,if_pos hi]
  rw [if_neg (by simp;omega),if_pos (by omega)]
  simp

theorem lengths_mid (ht : t₀ n ≤ i) (hi : i<d-1) : lengths (plan v) i = {slots n d i} := by
  simp only [lengths,plan,rule,hi,if_true,decide_eq_true_eq,if_neg hi.ne,empty_union]
  rw [← (last_iff hi ht).1,Icc_self]

theorem lengths_last : lengths (plan v) (d-1) = {0} := by simp [lengths,plan]

theorem all_slots (d n i : ℕ) : slots n d i ≤ 14 := by unfold slots;split_ifs <;> omega

theorem classify (hi : i ≤ d-1) (hl : l ∈ lengths (plan v) i) :
    (i=d-1 ∧ l=0) ∨ (t₀ n ≤ i ∧ i<d-1 ∧ l=slots n d i) := by
  rcases hi.eq_or_lt with rfl'|lt
  · rw [rfl',lengths_last] at hl
    exact Or.inl ⟨rfl',mem_singleton.mp hl⟩
  rcases lt_or_ge i (t₀ n) with early|late
  · rw [lengths_before v early] at hl
    simp at hl
  rw [lengths_mid v late lt] at hl
  exact Or.inr ⟨late,lt,mem_singleton.mp hl⟩

end
end TreeAudit.LineLongPlan

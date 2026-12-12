import TreeAudit.Subtree
import TreeAudit.Residual
import TreeAudit.MiddleDepth

/-!
Between jumps of the counting threshold, a proof at the greatest depth
implies all the earlier bounds by restriction to a subtree.
-/
namespace TreeAudit.Peaks
open Window

def jump (d : ℕ) : Bool :=
  decide ((Sweep.scan d).dim+1 < (Sweep.scan (d+1)).dim)

theorem jump_iff (d : ℕ) : jump d = true ↔ threshold d+1 < threshold (d+1) := by
  simp only [jump,decide_eq_true_eq,Sweep.dim]

theorem descend {s b : ℕ} (top : dimension b ≤ threshold b + 1)
    (h : ∀ i, s ≤ i → i < b → jump i = true → dimension i ≤ threshold i+1)
    (d : ℕ) (lo : s ≤ d) (hi : d ≤ b) : dimension d ≤ threshold d + 1 := by
  induction hi using Nat.decreasingInduction with
  | self => exact top
  | of_succ d hd ih =>
    by_cases hj : jump d = true
    · exact h d lo hd hj
    rw [jump_iff] at hj
    exact Subtree.transfer d (le_of_not_gt hj) (ih (by omega))

def key (d : ℕ) : Bool := decide (50 ≤ d) && jump d

theorem between {b : ℕ} (big : ∀ d, b ≤ d → dimension d ≤ threshold d+1) :
    OneExtra ↔ ∀ i, i < b → key i = true → dimension i ≤ threshold i + 1 := by
  constructor
  · intro all i _ hi
    have hi' : 50 ≤ i := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hi).1
    exact all i (by omega)
  · intro selected d pos
    by_cases hd : d ≤ 49
    · exact (T16Range.through49 d pos hd).2
    rcases le_total b d with h|h
    · exact big d h
    exact descend (s:=50) (big b le_rfl) (fun i lo hi hj =>
      selected i hi (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true lo,hj⟩)) d (by omega) h

end TreeAudit.Peaks

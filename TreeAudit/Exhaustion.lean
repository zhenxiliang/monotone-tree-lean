import TreeAudit.Sharp
import TreeAudit.BatchDepth
import TreeAudit.PeakCoverage

/-! Reduction to a closed list of 68 remaining grid instances and the
small-tree construction. The two finite interval checks use the exact
counting threshold, calculated by Pascal recurrence. -/
namespace TreeAudit.Exhaustion
open Coverage
set_option maxRecDepth 25000
set_option maxHeartbeats 80000000

def firstCases : List ℕ :=
  [60, 63, 66, 70, 73, 76, 80, 83, 87, 90,
   93, 97, 100, 103, 107, 110, 113, 117, 120, 124,
   127, 130, 134, 137, 140, 144, 147, 151, 154, 157]

def middleCases : List ℕ :=
  [161, 164, 168, 171, 174, 178, 181, 184, 188, 191,
   195, 198, 201, 205, 208, 212, 215, 218, 222]

def lastCases : List ℕ :=
  [225, 228, 232, 235, 239, 242, 245, 249, 252, 256,
   259, 262, 266, 269, 272, 276, 279, 283, 286]

def gridCases := firstCases ++ middleCases ++ lastCases

theorem upper (d : ℕ) (hd : 287 ≤ d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d+1 :=
  from_batch (fun i h => (batch_one_extra i h).2) d hd

theorem checked : sweep gridCases 57 287 = true := by decide +kernel

theorem sufficient (small : ∀ d, 1 ≤ d → d ≤ 56 → dimension d ≤ threshold d+1)
    (first : AllProved firstCases) (middle : AllProved middleCases)
    (last : AllProved lastCases) : OneExtra := by
  apply complete (a:=57) (b:=287) (D:=gridCases) (fun d hd hi => small d hd (by omega))
    (fun d hd => (upper d hd).2) _ checked
  intro i hi
  simp only [gridCases,List.mem_append] at hi
  rcases hi with (h|h)|h
  · exact first i h
  · exact middle i h
  · exact last i h

end TreeAudit.Exhaustion

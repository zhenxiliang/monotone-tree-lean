import TreeAudit.AllDepths

/-! Final audit of the same finite selector used for the progress reports.
The main proof in AllDepths is independent of this additional count. -/
namespace TreeAudit.Snapshot
open Peaks Coverage Exhaustion
set_option maxRecDepth 24000
set_option maxHeartbeats 60000000

def finished : List ℕ := [50,53,56] ++ gridCases

theorem individual : AllProved finished := by
  intro i h
  simp only [finished,List.mem_append,gridCases] at h
  rcases h with small | ((first | middle) | last)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl | rfl | rfl <;>
      exact (T19Range.through58 _ (by decide) (by decide)).2
  · exact first_proved i first
  · exact middle_proved i middle
  · exact last_proved i last

def keep (i : ℕ) : Bool := key i && decide (i ∉ finished)
def pending := (Finset.range 287).filter (fun i => keep i = true)

theorem count : pending.card = 0 := by
  rw [pending, Window.count_exact]
  decide +kernel

theorem equivalence :
    OneExtra ↔ ∀ i ∈ pending, dimension i ≤ threshold i + 1 := by
  rw [between (b:=287) (fun i h => (upper i h).2)]
  constructor
  · intro h i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact h i (Finset.mem_range.mp a) (Bool.and_eq_true _ _ |>.mp b).1
  · intro h i hi k
    by_cases ok : i ∈ finished
    · exact individual i ok
    exact h i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,
      Bool.and_eq_true _ _ |>.mpr ⟨k,decide_eq_true ok⟩⟩)

theorem original_equivalence :
    Original.Conjecture ↔ ∀ i ∈ pending, dimension i ≤ threshold i + 1 :=
  Original.equivalent.symm.trans equivalence

theorem confirmed (d : ℕ) : threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := all_depths d

end TreeAudit.Snapshot

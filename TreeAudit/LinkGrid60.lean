import TreeAudit.Cutoffs
import TreeAudit.Terminal60
import TreeAudit.Pages60

/-! Assembly of all scalar conditions for the depth-60 instance. -/
namespace TreeAudit.Fixed60
open Finset hiding val
open PlanFixed Route MomentCheck PsiFixed

theorem embed_if_regular
    (rows : ∀ t, data.start ≤ t → t < data.stop → regular t) :
    Embeds 60 80 := by
  obtain ⟨mesh,start,pay⟩ := last_ready
  apply embed_of_moment _ mesh start pay endCost
  intro t ht l hmem
  obtain ⟨lo,hi⟩ := mem_Ico.mp ht
  have lower : data.start < t := by
    rcases lo.eq_or_lt with eq|lt
    · subst t
      change l ∈ lengths P P.start at hmem
      rw [beginning] at hmem
      simp at hmem
    · exact lt
  have mark := (Program.marked_iff (Program.validPlan checked) lo hi.le).mp hmem
  have le := Program.length_bound (Program.validPlan checked) lo hi.le hmem
  exact grid checked init_ok lower hi hmem (rows t lo hi l le mark)

theorem threshold60 : threshold 60 = 79 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)

end TreeAudit.Fixed60

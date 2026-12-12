import TreeAudit.MassFixed
import TreeAudit.Init134

namespace TreeAudit.Fixed134
open TreeAudit.PlanFixed
open Finset hiding val
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

theorem mass_ok : data.each (data.checkMass initData.R0) = true := by decide +kernel

theorem actual_budget : F.sumBudget (fun t l =>
    Route.initialRate P (PsiFixed.val data.Q initData.R0) (PsiFixed.val data.Q (data.rate t l)) t l) < 1 :=
  Program.actual_budget checked mass_ok

theorem embed_of_grids
    (grids : ∀ t ∈ Icc data.start data.stop, ∀ l ∈ Route.lengths P t,
      Nonempty (Refined.Grid init t l (PsiFixed.val data.Q (data.moment t l))
        (PsiFixed.val data.Q (data.rate t l)))) :
    Embeds 134 176 :=
  Program.embed_of_grids checked initData init_ok (by decide +kernel) (by decide +kernel)
    mass_ok grids

end TreeAudit.Fixed134

import TreeAudit.Proved60
import AuditTools
open Lean
set_option maxHeartbeats 100000000
run_cmd do
  let mut goals := #[`TreeAudit.Fixed60.regular_all,`TreeAudit.Fixed60.last_complete,
    `TreeAudit.Fixed60.endCost,`TreeAudit.Moment.criterion,`TreeAudit.Tau.compare,
    `TreeAudit.Fixed60.init_ok,`TreeAudit.Fixed60.checked,`TreeAudit.Fixed60.mass_ok,
    `TreeAudit.Fixed60.sumBudget,`TreeAudit.Fixed60.cap]
  for i in [24:59] do
    goals := goals.push (Name.str `TreeAudit.Fixed60 ("regular" ++ toString i))
  IndependentAudit.audit (← getEnv) `TreeAudit.Fixed60.tree60 goals 0
#print axioms TreeAudit.Fixed60.tree60

import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass56_0 : passes data initData 56 0 page56_0 = true := by
  decide +kernel
end TreeAudit.Fixed60

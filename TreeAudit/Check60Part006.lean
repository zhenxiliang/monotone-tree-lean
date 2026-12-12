import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass54_2 : passes data initData 54 2 page54_2 = true := by
  decide +kernel
theorem pass54_0 : passes data initData 54 0 page54_0 = true := by
  decide +kernel
end TreeAudit.Fixed60

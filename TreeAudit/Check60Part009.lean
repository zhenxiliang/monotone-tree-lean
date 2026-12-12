import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass55_3 : passes data initData 55 3 page55_3 = true := by
  decide +kernel
theorem pass55_0 : passes data initData 55 0 page55_0 = true := by
  decide +kernel
end TreeAudit.Fixed60

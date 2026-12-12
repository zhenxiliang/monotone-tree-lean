import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass49_1 : passes data initData 49 1 page49_1 = true := by
  decide +kernel
theorem pass49_2 : passes data initData 49 2 page49_2 = true := by
  decide +kernel
theorem pass49_0 : passes data initData 49 0 page49_0 = true := by
  decide +kernel
theorem pass50_1 : passes data initData 50 1 page50_1 = true := by
  decide +kernel
theorem pass50_2 : passes data initData 50 2 page50_2 = true := by
  decide +kernel
theorem pass50_0 : passes data initData 50 0 page50_0 = true := by
  decide +kernel
theorem pass51_1 : passes data initData 51 1 page51_1 = true := by
  decide +kernel
theorem pass51_2 : passes data initData 51 2 page51_2 = true := by
  decide +kernel
end TreeAudit.Fixed60

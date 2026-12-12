import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass46_1 : passes data initData 46 1 page46_1 = true := by
  decide +kernel
theorem pass46_0 : passes data initData 46 0 page46_0 = true := by
  decide +kernel
theorem pass47_1 : passes data initData 47 1 page47_1 = true := by
  decide +kernel
theorem pass47_2 : passes data initData 47 2 page47_2 = true := by
  decide +kernel
theorem pass47_0 : passes data initData 47 0 page47_0 = true := by
  decide +kernel
theorem pass48_1 : passes data initData 48 1 page48_1 = true := by
  decide +kernel
theorem pass48_2 : passes data initData 48 2 page48_2 = true := by
  decide +kernel
theorem pass48_0 : passes data initData 48 0 page48_0 = true := by
  decide +kernel
end TreeAudit.Fixed60

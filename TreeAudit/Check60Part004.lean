import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass52_2 : passes data initData 52 2 page52_2 = true := by
  decide +kernel
theorem pass52_0 : passes data initData 52 0 page52_0 = true := by
  decide +kernel
theorem pass53_1seg0 : segment (item data initData 53 1 page53_1) 0 16 = true := by decide +kernel
theorem pass53_1seg16 : segment (item data initData 53 1 page53_1) 16 23 = true := by decide +kernel
theorem pass53_1 : passes data initData 53 1 page53_1 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 23 at hi
  by_cases lt0 : i < 16
  · exact span pass53_1seg0 (by omega) lt0
  exact span pass53_1seg16 (by omega) hi
end TreeAudit.Fixed60

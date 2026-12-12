import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass53_2 : passes data initData 53 2 page53_2 = true := by
  decide +kernel
theorem pass53_0 : passes data initData 53 0 page53_0 = true := by
  decide +kernel
theorem pass54_1seg0 : segment (item data initData 54 1 page54_1) 0 16 = true := by decide +kernel
theorem pass54_1seg16 : segment (item data initData 54 1 page54_1) 16 19 = true := by decide +kernel
theorem pass54_1 : passes data initData 54 1 page54_1 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 19 at hi
  by_cases lt0 : i < 16
  · exact span pass54_1seg0 (by omega) lt0
  exact span pass54_1seg16 (by omega) hi
end TreeAudit.Fixed60

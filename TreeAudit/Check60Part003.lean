import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass51_0 : passes data initData 51 0 page51_0 = true := by
  decide +kernel
theorem pass52_1seg0 : segment (item data initData 52 1 page52_1) 0 16 = true := by decide +kernel
theorem pass52_1seg16 : segment (item data initData 52 1 page52_1) 16 17 = true := by decide +kernel
theorem pass52_1 : passes data initData 52 1 page52_1 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 17 at hi
  by_cases lt0 : i < 16
  · exact span pass52_1seg0 (by omega) lt0
  exact span pass52_1seg16 (by omega) hi
end TreeAudit.Fixed60

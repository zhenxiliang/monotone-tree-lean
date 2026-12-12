import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass55_1seg0 : segment (item data initData 55 1 page55_1) 0 16 = true := by decide +kernel
theorem pass55_1seg16 : segment (item data initData 55 1 page55_1) 16 31 = true := by decide +kernel
theorem pass55_1 : passes data initData 55 1 page55_1 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 31 at hi
  by_cases lt0 : i < 16
  · exact span pass55_1seg0 (by omega) lt0
  exact span pass55_1seg16 (by omega) hi
end TreeAudit.Fixed60

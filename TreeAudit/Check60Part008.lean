import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass55_2seg0 : segment (item data initData 55 2 page55_2) 0 16 = true := by decide +kernel
theorem pass55_2seg16 : segment (item data initData 55 2 page55_2) 16 25 = true := by decide +kernel
theorem pass55_2 : passes data initData 55 2 page55_2 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 25 at hi
  by_cases lt0 : i < 16
  · exact span pass55_2seg0 (by omega) lt0
  exact span pass55_2seg16 (by omega) hi
end TreeAudit.Fixed60

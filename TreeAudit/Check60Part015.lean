import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass57_2seg0 : segment (item data initData 57 2 page57_2) 0 16 = true := by decide +kernel
theorem pass57_2seg16 : segment (item data initData 57 2 page57_2) 16 32 = true := by decide +kernel
theorem pass57_2seg32 : segment (item data initData 57 2 page57_2) 32 48 = true := by decide +kernel
theorem pass57_2seg48 : segment (item data initData 57 2 page57_2) 48 54 = true := by decide +kernel
theorem pass57_2 : passes data initData 57 2 page57_2 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 54 at hi
  by_cases lt0 : i < 16
  · exact span pass57_2seg0 (by omega) lt0
  by_cases lt16 : i < 32
  · exact span pass57_2seg16 (by omega) lt16
  by_cases lt32 : i < 48
  · exact span pass57_2seg32 (by omega) lt32
  exact span pass57_2seg48 (by omega) hi
end TreeAudit.Fixed60

import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass57_0seg0 : segment (item data initData 57 0 page57_0) 0 16 = true := by decide +kernel
theorem pass57_0seg16 : segment (item data initData 57 0 page57_0) 16 32 = true := by decide +kernel
theorem pass57_0seg32 : segment (item data initData 57 0 page57_0) 32 41 = true := by decide +kernel
theorem pass57_0 : passes data initData 57 0 page57_0 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 41 at hi
  by_cases lt0 : i < 16
  · exact span pass57_0seg0 (by omega) lt0
  by_cases lt16 : i < 32
  · exact span pass57_0seg16 (by omega) lt16
  exact span pass57_0seg32 (by omega) hi
end TreeAudit.Fixed60

import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass57_5seg0 : segment (item data initData 57 5 page57_5) 0 16 = true := by decide +kernel
theorem pass57_5seg16 : segment (item data initData 57 5 page57_5) 16 32 = true := by decide +kernel
theorem pass57_5seg32 : segment (item data initData 57 5 page57_5) 32 44 = true := by decide +kernel
theorem pass57_5 : passes data initData 57 5 page57_5 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 44 at hi
  by_cases lt0 : i < 16
  · exact span pass57_5seg0 (by omega) lt0
  by_cases lt16 : i < 32
  · exact span pass57_5seg16 (by omega) lt16
  exact span pass57_5seg32 (by omega) hi
end TreeAudit.Fixed60

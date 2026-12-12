import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass57_4seg0 : segment (item data initData 57 4 page57_4) 0 16 = true := by decide +kernel
theorem pass57_4seg16 : segment (item data initData 57 4 page57_4) 16 32 = true := by decide +kernel
theorem pass57_4seg32 : segment (item data initData 57 4 page57_4) 32 45 = true := by decide +kernel
theorem pass57_4 : passes data initData 57 4 page57_4 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 45 at hi
  by_cases lt0 : i < 16
  · exact span pass57_4seg0 (by omega) lt0
  by_cases lt16 : i < 32
  · exact span pass57_4seg16 (by omega) lt16
  exact span pass57_4seg32 (by omega) hi
end TreeAudit.Fixed60

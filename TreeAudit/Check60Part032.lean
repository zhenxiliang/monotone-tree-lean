import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass58_0seg0 : segment (item data initData 58 0 page58_0) 0 16 = true := by decide +kernel
theorem pass58_0seg16 : segment (item data initData 58 0 page58_0) 16 32 = true := by decide +kernel
theorem pass58_0seg32 : segment (item data initData 58 0 page58_0) 32 48 = true := by decide +kernel
theorem pass58_0seg48 : segment (item data initData 58 0 page58_0) 48 64 = true := by decide +kernel
theorem pass58_0seg64 : segment (item data initData 58 0 page58_0) 64 75 = true := by decide +kernel
theorem pass58_0 : passes data initData 58 0 page58_0 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 75 at hi
  by_cases lt0 : i < 16
  · exact span pass58_0seg0 (by omega) lt0
  by_cases lt16 : i < 32
  · exact span pass58_0seg16 (by omega) lt16
  by_cases lt32 : i < 48
  · exact span pass58_0seg32 (by omega) lt32
  by_cases lt48 : i < 64
  · exact span pass58_0seg48 (by omega) lt48
  exact span pass58_0seg64 (by omega) hi
end TreeAudit.Fixed60

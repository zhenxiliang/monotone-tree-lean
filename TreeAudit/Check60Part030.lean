import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass58_12seg0 : segment (item data initData 58 12 page58_12) 0 16 = true := by decide +kernel
theorem pass58_12seg16 : segment (item data initData 58 12 page58_12) 16 32 = true := by decide +kernel
theorem pass58_12seg32 : segment (item data initData 58 12 page58_12) 32 48 = true := by decide +kernel
theorem pass58_12seg48 : segment (item data initData 58 12 page58_12) 48 64 = true := by decide +kernel
theorem pass58_12seg64 : segment (item data initData 58 12 page58_12) 64 80 = true := by decide +kernel
theorem pass58_12seg80 : segment (item data initData 58 12 page58_12) 80 92 = true := by decide +kernel
theorem pass58_12 : passes data initData 58 12 page58_12 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 92 at hi
  by_cases lt0 : i < 16
  · exact span pass58_12seg0 (by omega) lt0
  by_cases lt16 : i < 32
  · exact span pass58_12seg16 (by omega) lt16
  by_cases lt32 : i < 48
  · exact span pass58_12seg32 (by omega) lt32
  by_cases lt48 : i < 64
  · exact span pass58_12seg48 (by omega) lt48
  by_cases lt64 : i < 80
  · exact span pass58_12seg64 (by omega) lt64
  exact span pass58_12seg80 (by omega) hi
end TreeAudit.Fixed60

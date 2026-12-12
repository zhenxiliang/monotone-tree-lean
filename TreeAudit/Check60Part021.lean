import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass58_3seg0 : segment (item data initData 58 3 page58_3) 0 16 = true := by decide +kernel
theorem pass58_3seg16 : segment (item data initData 58 3 page58_3) 16 32 = true := by decide +kernel
theorem pass58_3seg32 : segment (item data initData 58 3 page58_3) 32 48 = true := by decide +kernel
theorem pass58_3seg48 : segment (item data initData 58 3 page58_3) 48 64 = true := by decide +kernel
theorem pass58_3seg64 : segment (item data initData 58 3 page58_3) 64 80 = true := by decide +kernel
theorem pass58_3seg80 : segment (item data initData 58 3 page58_3) 80 96 = true := by decide +kernel
theorem pass58_3seg96 : segment (item data initData 58 3 page58_3) 96 112 = true := by decide +kernel
theorem pass58_3seg112 : segment (item data initData 58 3 page58_3) 112 126 = true := by decide +kernel
theorem pass58_3 : passes data initData 58 3 page58_3 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 126 at hi
  by_cases lt0 : i < 16
  · exact span pass58_3seg0 (by omega) lt0
  by_cases lt16 : i < 32
  · exact span pass58_3seg16 (by omega) lt16
  by_cases lt32 : i < 48
  · exact span pass58_3seg32 (by omega) lt32
  by_cases lt48 : i < 64
  · exact span pass58_3seg48 (by omega) lt48
  by_cases lt64 : i < 80
  · exact span pass58_3seg64 (by omega) lt64
  by_cases lt80 : i < 96
  · exact span pass58_3seg80 (by omega) lt80
  by_cases lt96 : i < 112
  · exact span pass58_3seg96 (by omega) lt96
  exact span pass58_3seg112 (by omega) hi
end TreeAudit.Fixed60

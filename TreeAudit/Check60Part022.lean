import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass58_4seg0 : segment (item data initData 58 4 page58_4) 0 16 = true := by decide +kernel
theorem pass58_4seg16 : segment (item data initData 58 4 page58_4) 16 32 = true := by decide +kernel
theorem pass58_4seg32 : segment (item data initData 58 4 page58_4) 32 48 = true := by decide +kernel
theorem pass58_4seg48 : segment (item data initData 58 4 page58_4) 48 64 = true := by decide +kernel
theorem pass58_4seg64 : segment (item data initData 58 4 page58_4) 64 80 = true := by decide +kernel
theorem pass58_4seg80 : segment (item data initData 58 4 page58_4) 80 96 = true := by decide +kernel
theorem pass58_4seg96 : segment (item data initData 58 4 page58_4) 96 112 = true := by decide +kernel
theorem pass58_4seg112 : segment (item data initData 58 4 page58_4) 112 123 = true := by decide +kernel
theorem pass58_4 : passes data initData 58 4 page58_4 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 123 at hi
  by_cases lt0 : i < 16
  · exact span pass58_4seg0 (by omega) lt0
  by_cases lt16 : i < 32
  · exact span pass58_4seg16 (by omega) lt16
  by_cases lt32 : i < 48
  · exact span pass58_4seg32 (by omega) lt32
  by_cases lt48 : i < 64
  · exact span pass58_4seg48 (by omega) lt48
  by_cases lt64 : i < 80
  · exact span pass58_4seg64 (by omega) lt64
  by_cases lt80 : i < 96
  · exact span pass58_4seg80 (by omega) lt80
  by_cases lt96 : i < 112
  · exact span pass58_4seg96 (by omega) lt96
  exact span pass58_4seg112 (by omega) hi
end TreeAudit.Fixed60

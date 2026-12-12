import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass58_6seg0 : segment (item data initData 58 6 page58_6) 0 16 = true := by decide +kernel
theorem pass58_6seg16 : segment (item data initData 58 6 page58_6) 16 32 = true := by decide +kernel
theorem pass58_6seg32 : segment (item data initData 58 6 page58_6) 32 48 = true := by decide +kernel
theorem pass58_6seg48 : segment (item data initData 58 6 page58_6) 48 64 = true := by decide +kernel
theorem pass58_6seg64 : segment (item data initData 58 6 page58_6) 64 80 = true := by decide +kernel
theorem pass58_6seg80 : segment (item data initData 58 6 page58_6) 80 96 = true := by decide +kernel
theorem pass58_6seg96 : segment (item data initData 58 6 page58_6) 96 112 = true := by decide +kernel
theorem pass58_6seg112 : segment (item data initData 58 6 page58_6) 112 128 = true := by decide +kernel
theorem pass58_6seg128 : segment (item data initData 58 6 page58_6) 128 135 = true := by decide +kernel
theorem pass58_6 : passes data initData 58 6 page58_6 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 135 at hi
  by_cases lt0 : i < 16
  · exact span pass58_6seg0 (by omega) lt0
  by_cases lt16 : i < 32
  · exact span pass58_6seg16 (by omega) lt16
  by_cases lt32 : i < 48
  · exact span pass58_6seg32 (by omega) lt32
  by_cases lt48 : i < 64
  · exact span pass58_6seg48 (by omega) lt48
  by_cases lt64 : i < 80
  · exact span pass58_6seg64 (by omega) lt64
  by_cases lt80 : i < 96
  · exact span pass58_6seg80 (by omega) lt80
  by_cases lt96 : i < 112
  · exact span pass58_6seg96 (by omega) lt96
  by_cases lt112 : i < 128
  · exact span pass58_6seg112 (by omega) lt112
  exact span pass58_6seg128 (by omega) hi
end TreeAudit.Fixed60

import TreeAudit.Pages60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem pass56_1seg0 : segment (item data initData 56 1 page56_1) 0 16 = true := by decide +kernel
theorem pass56_1seg16 : segment (item data initData 56 1 page56_1) 16 32 = true := by decide +kernel
theorem pass56_1seg32 : segment (item data initData 56 1 page56_1) 32 43 = true := by decide +kernel
theorem pass56_1 : passes data initData 56 1 page56_1 = true := by
  apply complete (by decide +kernel)
  intro i hi
  change i < 43 at hi
  by_cases lt0 : i < 16
  · exact span pass56_1seg0 (by omega) lt0
  by_cases lt16 : i < 32
  · exact span pass56_1seg16 (by omega) lt16
  exact span pass56_1seg32 (by omega) hi
end TreeAudit.Fixed60

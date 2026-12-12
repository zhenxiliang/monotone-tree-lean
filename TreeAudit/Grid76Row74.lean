import TreeAudit.Grid76Row74At0
import TreeAudit.Grid76Row74At7
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed76
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row74 : row data initData cuts 74 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 12 at hl
  interval_cases l
  · exact col74_0
  · exact col74_1
  · exact col74_2
  · exact col74_3
  · exact col74_4
  · exact col74_5
  · exact col74_6
  · exact col74_7
  · exact col74_8
  · exact col74_9
  · exact col74_10
  · exact col74_11
  · exact col74_12
end TreeAudit.Fixed76

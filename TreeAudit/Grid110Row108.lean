import TreeAudit.Grid110Row108At0
import TreeAudit.Grid110Row108At12
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed110
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row108 : row data initData cuts 108 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 15 at hl
  interval_cases l
  · exact col108_0
  · exact col108_1
  · exact col108_2
  · exact col108_3
  · exact col108_4
  · exact col108_5
  · exact col108_6
  · exact col108_7
  · exact col108_8
  · exact col108_9
  · exact col108_10
  · exact col108_11
  · exact col108_12
  · exact col108_13
  · exact col108_14
  · exact col108_15
end TreeAudit.Fixed110

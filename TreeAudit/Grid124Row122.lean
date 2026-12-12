import TreeAudit.Grid124Row122At0
import TreeAudit.Grid124Row122At10
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed124
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row122 : row data initData cuts 122 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 16 at hl
  interval_cases l
  · exact col122_0
  · exact col122_1
  · exact col122_2
  · exact col122_3
  · exact col122_4
  · exact col122_5
  · exact col122_6
  · exact col122_7
  · exact col122_8
  · exact col122_9
  · exact col122_10
  · exact col122_11
  · exact col122_12
  · exact col122_13
  · exact col122_14
  · exact col122_15
  · exact col122_16
end TreeAudit.Fixed124

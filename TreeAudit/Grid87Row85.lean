import TreeAudit.Grid87Row85At0
import TreeAudit.Grid87Row85At9
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed87
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row85 : row data initData cuts 85 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 12 at hl
  interval_cases l
  · exact col85_0
  · exact col85_1
  · exact col85_2
  · exact col85_3
  · exact col85_4
  · exact col85_5
  · exact col85_6
  · exact col85_7
  · exact col85_8
  · exact col85_9
  · exact col85_10
  · exact col85_11
  · exact col85_12
end TreeAudit.Fixed87

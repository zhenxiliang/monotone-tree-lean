import TreeAudit.Grid103Row101At0
import TreeAudit.Grid103Row101At11
import TreeAudit.Grid103Row101At19
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed103
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row101 : row data initData cuts 101 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 20 at hl
  interval_cases l
  · exact col101_0
  · exact col101_1
  · exact col101_2
  · exact col101_3
  · exact col101_4
  · exact col101_5
  · exact col101_6
  · exact col101_7
  · exact col101_8
  · exact col101_9
  · exact col101_10
  · exact col101_11
  · exact col101_12
  · exact col101_13
  · exact col101_14
  · exact col101_15
  · exact col101_16
  · exact col101_17
  · exact col101_18
  · exact col101_19
  · exact col101_20
end TreeAudit.Fixed103

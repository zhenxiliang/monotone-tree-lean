import TreeAudit.Grid107Row105At0
import TreeAudit.Grid107Row105At15
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed107
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row105 : row data initData cuts 105 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 19 at hl
  interval_cases l
  · exact col105_0
  · exact col105_1
  · exact col105_2
  · exact col105_3
  · exact col105_4
  · exact col105_5
  · exact col105_6
  · exact col105_7
  · exact col105_8
  · exact col105_9
  · exact col105_10
  · exact col105_11
  · exact col105_12
  · exact col105_13
  · exact col105_14
  · exact col105_15
  · exact col105_16
  · exact col105_17
  · exact col105_18
  · exact col105_19
end TreeAudit.Fixed107

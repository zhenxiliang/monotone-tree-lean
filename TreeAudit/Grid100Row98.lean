import TreeAudit.Grid100Row98At0
import TreeAudit.Grid100Row98At13
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed100
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row98 : row data initData cuts 98 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 19 at hl
  interval_cases l
  · exact col98_0
  · exact col98_1
  · exact col98_2
  · exact col98_3
  · exact col98_4
  · exact col98_5
  · exact col98_6
  · exact col98_7
  · exact col98_8
  · exact col98_9
  · exact col98_10
  · exact col98_11
  · exact col98_12
  · exact col98_13
  · exact col98_14
  · exact col98_15
  · exact col98_16
  · exact col98_17
  · exact col98_18
  · exact col98_19
end TreeAudit.Fixed100

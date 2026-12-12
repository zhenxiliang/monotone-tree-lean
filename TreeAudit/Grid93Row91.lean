import TreeAudit.Grid93Row91At0
import TreeAudit.Grid93Row91At12
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed93
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row91 : row data initData cuts 91 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 17 at hl
  interval_cases l
  · exact col91_0
  · exact col91_1
  · exact col91_2
  · exact col91_3
  · exact col91_4
  · exact col91_5
  · exact col91_6
  · exact col91_7
  · exact col91_8
  · exact col91_9
  · exact col91_10
  · exact col91_11
  · exact col91_12
  · exact col91_13
  · exact col91_14
  · exact col91_15
  · exact col91_16
  · exact col91_17
end TreeAudit.Fixed93

import TreeAudit.Grid66Row64At0
import TreeAudit.Grid66Row64At6
import TreeAudit.Grid66Row64At8
import TreeAudit.Grid66Row64At10
import TreeAudit.Grid66Row64At12
import TreeAudit.Grid66Row64At14
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed66
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row64 : row data initData cuts 64 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 15 at hl
  interval_cases l
  · exact col64_0
  · exact col64_1
  · exact col64_2
  · exact col64_3
  · exact col64_4
  · exact col64_5
  · exact col64_6
  · exact col64_7
  · exact col64_8
  · exact col64_9
  · exact col64_10
  · exact col64_11
  · exact col64_12
  · exact col64_13
  · exact col64_14
  · exact col64_15
end TreeAudit.Fixed66

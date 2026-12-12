import TreeAudit.Grid90Row88At0
import TreeAudit.Grid90Row88At8
import TreeAudit.Grid90Row88At11
import TreeAudit.Grid90Row88At15
import TreeAudit.Grid90Row88At20
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed90
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row88 : row data initData cuts 88 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 21 at hl
  interval_cases l
  · exact col88_0
  · exact col88_1
  · exact col88_2
  · exact col88_3
  · exact col88_4
  · exact col88_5
  · exact col88_6
  · exact col88_7
  · exact col88_8
  · exact col88_9
  · exact col88_10
  · exact col88_11
  · exact col88_12
  · exact col88_13
  · exact col88_14
  · exact col88_15
  · exact col88_16
  · exact col88_17
  · exact col88_18
  · exact col88_19
  · exact col88_20
  · exact col88_21
end TreeAudit.Fixed90

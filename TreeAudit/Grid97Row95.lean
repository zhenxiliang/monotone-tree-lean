import TreeAudit.Grid97Row95At0
import TreeAudit.Grid97Row95At8
import TreeAudit.Grid97Row95At11
import TreeAudit.Grid97Row95At15
import TreeAudit.Grid97Row95At20
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed97
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row95 : row data initData cuts 95 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 22 at hl
  interval_cases l
  · exact col95_0
  · exact col95_1
  · exact col95_2
  · exact col95_3
  · exact col95_4
  · exact col95_5
  · exact col95_6
  · exact col95_7
  · exact col95_8
  · exact col95_9
  · exact col95_10
  · exact col95_11
  · exact col95_12
  · exact col95_13
  · exact col95_14
  · exact col95_15
  · exact col95_16
  · exact col95_17
  · exact col95_18
  · exact col95_19
  · exact col95_20
  · exact col95_21
  · exact col95_22
end TreeAudit.Fixed97

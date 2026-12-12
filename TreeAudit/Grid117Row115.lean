import TreeAudit.Grid117Row115At0
import TreeAudit.Grid117Row115At11
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed117
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row115 : row data initData cuts 115 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 17 at hl
  interval_cases l
  · exact col115_0
  · exact col115_1
  · exact col115_2
  · exact col115_3
  · exact col115_4
  · exact col115_5
  · exact col115_6
  · exact col115_7
  · exact col115_8
  · exact col115_9
  · exact col115_10
  · exact col115_11
  · exact col115_12
  · exact col115_13
  · exact col115_14
  · exact col115_15
  · exact col115_16
  · exact col115_17
end TreeAudit.Fixed117

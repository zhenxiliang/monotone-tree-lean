import TreeAudit.Grid113Row111At0
import TreeAudit.Grid113Row111At13
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed113
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row111 : row data initData cuts 111 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 18 at hl
  interval_cases l
  · exact col111_0
  · exact col111_1
  · exact col111_2
  · exact col111_3
  · exact col111_4
  · exact col111_5
  · exact col111_6
  · exact col111_7
  · exact col111_8
  · exact col111_9
  · exact col111_10
  · exact col111_11
  · exact col111_12
  · exact col111_13
  · exact col111_14
  · exact col111_15
  · exact col111_16
  · exact col111_17
  · exact col111_18
end TreeAudit.Fixed113

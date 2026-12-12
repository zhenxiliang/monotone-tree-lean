import TreeAudit.Grid80Row78At0
import TreeAudit.Grid80Row78At7
import TreeAudit.Grid80Row78At12
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed80
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row78 : row data initData cuts 78 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 14 at hl
  interval_cases l
  · exact col78_0
  · exact col78_1
  · exact col78_2
  · exact col78_3
  · exact col78_4
  · exact col78_5
  · exact col78_6
  · exact col78_7
  · exact col78_8
  · exact col78_9
  · exact col78_10
  · exact col78_11
  · exact col78_12
  · exact col78_13
  · exact col78_14
end TreeAudit.Fixed80

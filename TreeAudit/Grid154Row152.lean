import TreeAudit.Grid154Row152At0
import TreeAudit.Grid154Row152At14
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed154
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row152 : row data initData cuts 152 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 14 at hl
  interval_cases l
  · exact col152_0
  · exact col152_1
  · exact col152_2
  · exact col152_3
  · exact col152_4
  · exact col152_5
  · exact col152_6
  · exact col152_7
  · exact col152_8
  · exact col152_9
  · exact col152_10
  · exact col152_11
  · exact col152_12
  · exact col152_13
  · exact col152_14
end TreeAudit.Fixed154

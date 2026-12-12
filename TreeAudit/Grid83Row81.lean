import TreeAudit.Grid83Row81At0
import TreeAudit.Grid83Row81At9
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed83
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row81 : row data initData cuts 81 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 9 at hl
  interval_cases l
  · exact col81_0
  · exact col81_1
  · exact col81_2
  · exact col81_3
  · exact col81_4
  · exact col81_5
  · exact col81_6
  · exact col81_7
  · exact col81_8
  · exact col81_9
end TreeAudit.Fixed83

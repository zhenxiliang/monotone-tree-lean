import Mathlib.Tactic.IntervalCases
import TreeAudit.Grid70Row68At0
import TreeAudit.Grid70Row68At1
import TreeAudit.Grid70Row68At2
import TreeAudit.Grid70Row68At3
import TreeAudit.Grid70Row68At4
import TreeAudit.Grid70Row68At5
import TreeAudit.Grid70Row68At6
import TreeAudit.Grid70Row68At7
import TreeAudit.Grid70Row68At8
import TreeAudit.Grid70Row68At9
import TreeAudit.Grid70Row68At10
import TreeAudit.Grid70Row68At11
import TreeAudit.Grid70Row68At12
import TreeAudit.Grid70Row68At13
import TreeAudit.Grid70Row68At14
import TreeAudit.Grid70Row68At15
import TreeAudit.Grid70Row68At16
namespace TreeAudit.Fixed70
open TreeAudit.GridCalc
set_option maxHeartbeats 200000000
set_option maxRecDepth 42000
theorem row68 : row data initData cuts 68 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 16 at hl
  interval_cases l
  · exact col68_0
  · exact col68_1
  · exact col68_2
  · exact col68_3
  · exact col68_4
  · exact col68_5
  · exact col68_6
  · exact col68_7
  · exact col68_8
  · exact col68_9
  · exact col68_10
  · exact col68_11
  · exact col68_12
  · exact col68_13
  · exact col68_14
  · exact col68_15
  · exact col68_16
end TreeAudit.Fixed70

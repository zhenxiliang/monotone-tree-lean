import TreeAudit.Grid63Row61At0
import TreeAudit.Grid63Row61At4
import TreeAudit.Grid63Row61At5
import TreeAudit.Grid63Row61At6
import TreeAudit.Grid63Row61At7
import TreeAudit.Grid63Row61At8
import TreeAudit.Grid63Row61At9
import TreeAudit.Grid63Row61At10
import TreeAudit.Grid63Row61At11
import TreeAudit.Grid63Row61At12
import TreeAudit.Grid63Row61At13
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed63
open TreeAudit.TauCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row61 : row data initData cuts 61 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 13 at hl
  interval_cases l
  · exact col61_0
  · exact col61_1
  · exact col61_2
  · exact col61_3
  · exact col61_4
  · exact col61_5
  · exact col61_6
  · exact col61_7
  · exact col61_8
  · exact col61_9
  · exact col61_10
  · exact col61_11
  · exact col61_12
  · exact col61_13
end TreeAudit.Fixed63

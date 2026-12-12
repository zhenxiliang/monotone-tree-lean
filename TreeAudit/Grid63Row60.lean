import TreeAudit.Grid63Row60At0
import TreeAudit.Grid63Row60At2
import TreeAudit.Grid63Row60At3
import TreeAudit.Grid63Row60At4
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed63
open TreeAudit.TauCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row60 : row data initData cuts 60 = true := by
  apply row_of_columns
  intro l hl
  change l ≤ 4 at hl
  interval_cases l
  · exact col60_0
  · exact col60_1
  · exact col60_2
  · exact col60_3
  · exact col60_4
end TreeAudit.Fixed63

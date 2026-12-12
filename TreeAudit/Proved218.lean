import TreeAudit.Grid218Row186
import TreeAudit.Grid218Row192
import TreeAudit.Grid218Row198
import TreeAudit.Grid218Row204
import TreeAudit.Grid218Row210
import TreeAudit.Grid218Row215
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed218
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree218 : Embeds 218 285 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 185 8585334400000000000000000000000000000000000000000000000000000000000000000000000000 20989153140517561823837290436135181331594219018619773674657391421854599138797606679 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 217 at hi
    interval_cases t
    · exact row186
    · exact row187
    · exact row188
    · exact row189
    · exact row190
    · exact row191
    · exact row192
    · exact row193
    · exact row194
    · exact row195
    · exact row196
    · exact row197
    · exact row198
    · exact row199
    · exact row200
    · exact row201
    · exact row202
    · exact row203
    · exact row204
    · exact row205
    · exact row206
    · exact row207
    · exact row208
    · exact row209
    · exact row210
    · exact row211
    · exact row212
    · exact row213
    · exact row214
    · exact row215
    · exact row216
    · exact row217
theorem threshold218 : threshold 218 = 284 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one218 : dimension 218 ≤ threshold 218 + 1 := by
  rw [threshold218]
  exact dimension_le tree218
end TreeAudit.Fixed218

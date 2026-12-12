import TreeAudit.Grid222Row182
import TreeAudit.Grid222Row188
import TreeAudit.Grid222Row194
import TreeAudit.Grid222Row200
import TreeAudit.Grid222Row206
import TreeAudit.Grid222Row212
import TreeAudit.Grid222Row217
import TreeAudit.Grid222Row220
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed222
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree222 : Embeds 222 290 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 181 8978313830000000000000000000000000000000000000000000000000000000000000000000000000 21980633340319858284114347642356014700744783239632470701512315163171166110444263035 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 221 at hi
    interval_cases t
    · exact row182
    · exact row183
    · exact row184
    · exact row185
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
    · exact row218
    · exact row219
    · exact row220
    · exact row221
theorem threshold222 : threshold 222 = 289 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one222 : dimension 222 ≤ threshold 222 + 1 := by
  rw [threshold222]
  exact dimension_le tree222
end TreeAudit.Fixed222

import TreeAudit.Grid232Row199
import TreeAudit.Grid232Row204
import TreeAudit.Grid232Row209
import TreeAudit.Grid232Row214
import TreeAudit.Grid232Row219
import TreeAudit.Grid232Row224
import TreeAudit.Grid232Row228
import TreeAudit.Grid232Row230
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed232
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree232 : Embeds 232 303 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 198 9065606550000000000000000000000000000000000000000000000000000000000000000000000000 22201014983592992963475031070143659361955242186539673419705093055505373080824722546 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 231 at hi
    interval_cases t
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
    · exact row222
    · exact row223
    · exact row224
    · exact row225
    · exact row226
    · exact row227
    · exact row228
    · exact row229
    · exact row230
    · exact row231
theorem threshold232 : threshold 232 = 302 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one232 : dimension 232 ≤ threshold 232 + 1 := by
  rw [threshold232]
  exact dimension_le tree232
end TreeAudit.Fixed232

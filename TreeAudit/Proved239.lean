import TreeAudit.Grid239Row198
import TreeAudit.Grid239Row203
import TreeAudit.Grid239Row208
import TreeAudit.Grid239Row213
import TreeAudit.Grid239Row218
import TreeAudit.Grid239Row223
import TreeAudit.Grid239Row228
import TreeAudit.Grid239Row233
import TreeAudit.Grid239Row236
import TreeAudit.Grid239Row237
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed239
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree239 : Embeds 239 312 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 197 9594149670000000000000000000000000000000000000000000000000000000000000000000000000 23537979785742841953709216304755582905004104228026924209552505143611151340608087584 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 238 at hi
    interval_cases t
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
    · exact row232
    · exact row233
    · exact row234
    · exact row235
    · exact row236
    · exact row237
    · exact row238
theorem threshold239 : threshold 239 = 311 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one239 : dimension 239 ≤ threshold 239 + 1 := by
  rw [threshold239]
  exact dimension_le tree239
end TreeAudit.Fixed239

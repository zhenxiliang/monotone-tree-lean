import TreeAudit.Grid252Row218
import TreeAudit.Grid252Row223
import TreeAudit.Grid252Row228
import TreeAudit.Grid252Row233
import TreeAudit.Grid252Row238
import TreeAudit.Grid252Row243
import TreeAudit.Grid252Row248
import TreeAudit.Grid252Row250
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed252
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree252 : Embeds 252 329 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 217 9807684220000000000000000000000000000000000000000000000000000000000000000000000000 24078049276970527709472452436812744764019659318828955484746666237080788385201221482 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 251 at hi
    interval_cases t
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
    · exact row239
    · exact row240
    · exact row241
    · exact row242
    · exact row243
    · exact row244
    · exact row245
    · exact row246
    · exact row247
    · exact row248
    · exact row249
    · exact row250
    · exact row251
theorem threshold252 : threshold 252 = 328 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one252 : dimension 252 ≤ threshold 252 + 1 := by
  rw [threshold252]
  exact dimension_le tree252
end TreeAudit.Fixed252

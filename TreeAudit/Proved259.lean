import TreeAudit.Grid259Row225
import TreeAudit.Grid259Row230
import TreeAudit.Grid259Row235
import TreeAudit.Grid259Row240
import TreeAudit.Grid259Row245
import TreeAudit.Grid259Row250
import TreeAudit.Grid259Row255
import TreeAudit.Grid259Row257
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed259
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree259 : Embeds 259 338 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 224 10066500010000000000000000000000000000000000000000000000000000000000000000000000000 24734912968600452030058113637102547859612833045422367966718697934194144404285190851 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 258 at hi
    interval_cases t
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
    · exact row252
    · exact row253
    · exact row254
    · exact row255
    · exact row256
    · exact row257
    · exact row258
theorem threshold259 : threshold 259 = 337 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one259 : dimension 259 ≤ threshold 259 + 1 := by
  rw [threshold259]
  exact dimension_le tree259
end TreeAudit.Fixed259

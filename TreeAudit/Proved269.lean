import TreeAudit.Grid269Row235
import TreeAudit.Grid269Row240
import TreeAudit.Grid269Row245
import TreeAudit.Grid269Row250
import TreeAudit.Grid269Row255
import TreeAudit.Grid269Row260
import TreeAudit.Grid269Row265
import TreeAudit.Grid269Row267
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed269
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree269 : Embeds 269 351 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 234 10373716030000000000000000000000000000000000000000000000000000000000000000000000000 25514604864020534995236455092047178849600091793899637306378421541304627877726574328 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 268 at hi
    interval_cases t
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
    · exact row259
    · exact row260
    · exact row261
    · exact row262
    · exact row263
    · exact row264
    · exact row265
    · exact row266
    · exact row267
    · exact row268
theorem threshold269 : threshold 269 = 350 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one269 : dimension 269 ≤ threshold 269 + 1 := by
  rw [threshold269]
  exact dimension_le tree269
end TreeAudit.Fixed269

import TreeAudit.Grid266Row232
import TreeAudit.Grid266Row237
import TreeAudit.Grid266Row242
import TreeAudit.Grid266Row247
import TreeAudit.Grid266Row252
import TreeAudit.Grid266Row257
import TreeAudit.Grid266Row262
import TreeAudit.Grid266Row264
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed266
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree266 : Embeds 266 347 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 231 10243810850000000000000000000000000000000000000000000000000000000000000000000000000 25184853671608307873428729925714558349597127486639653997957592861345556052592694817 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 265 at hi
    interval_cases t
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
    · exact row259
    · exact row260
    · exact row261
    · exact row262
    · exact row263
    · exact row264
    · exact row265
theorem threshold266 : threshold 266 = 346 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one266 : dimension 266 ≤ threshold 266 + 1 := by
  rw [threshold266]
  exact dimension_le tree266
end TreeAudit.Fixed266

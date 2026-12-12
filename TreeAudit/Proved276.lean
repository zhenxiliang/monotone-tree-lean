import TreeAudit.Grid276Row241
import TreeAudit.Grid276Row246
import TreeAudit.Grid276Row251
import TreeAudit.Grid276Row256
import TreeAudit.Grid276Row261
import TreeAudit.Grid276Row266
import TreeAudit.Grid276Row271
import TreeAudit.Grid276Row274
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed276
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree276 : Embeds 276 360 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 240 10690036870000000000000000000000000000000000000000000000000000000000000000000000000 26319603893019720043487576027085054250511344618900011315397365205596113641026510556 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 275 at hi
    interval_cases t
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
    · exact row269
    · exact row270
    · exact row271
    · exact row272
    · exact row273
    · exact row274
    · exact row275
theorem threshold276 : threshold 276 = 359 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one276 : dimension 276 ≤ threshold 276 + 1 := by
  rw [threshold276]
  exact dimension_le tree276
end TreeAudit.Fixed276

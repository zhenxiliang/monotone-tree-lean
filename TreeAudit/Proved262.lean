import TreeAudit.Grid262Row229
import TreeAudit.Grid262Row234
import TreeAudit.Grid262Row239
import TreeAudit.Grid262Row244
import TreeAudit.Grid262Row249
import TreeAudit.Grid262Row254
import TreeAudit.Grid262Row258
import TreeAudit.Grid262Row260
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed262
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree262 : Embeds 262 342 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 228 10059416520000000000000000000000000000000000000000000000000000000000000000000000000 24716298612841555435295523211960219279251781296567606214414466329123665564099893612 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 261 at hi
    interval_cases t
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
    · exact row259
    · exact row260
    · exact row261
theorem threshold262 : threshold 262 = 341 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one262 : dimension 262 ≤ threshold 262 + 1 := by
  rw [threshold262]
  exact dimension_le tree262
end TreeAudit.Fixed262

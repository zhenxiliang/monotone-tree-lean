import TreeAudit.Grid256Row214
import TreeAudit.Grid256Row219
import TreeAudit.Grid256Row224
import TreeAudit.Grid256Row229
import TreeAudit.Grid256Row234
import TreeAudit.Grid256Row239
import TreeAudit.Grid256Row244
import TreeAudit.Grid256Row249
import TreeAudit.Grid256Row253
import TreeAudit.Grid256Row254
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed256
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree256 : Embeds 256 334 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 213 10149945850000000000000000000000000000000000000000000000000000000000000000000000000 24947035032294874291810306301767842496664704349666987073211863362634593945038200303 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 255 at hi
    interval_cases t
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
theorem threshold256 : threshold 256 = 333 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one256 : dimension 256 ≤ threshold 256 + 1 := by
  rw [threshold256]
  exact dimension_le tree256
end TreeAudit.Fixed256

import TreeAudit.Grid272Row238
import TreeAudit.Grid272Row243
import TreeAudit.Grid272Row248
import TreeAudit.Grid272Row253
import TreeAudit.Grid272Row258
import TreeAudit.Grid272Row263
import TreeAudit.Grid272Row268
import TreeAudit.Grid272Row270
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed272
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree272 : Embeds 272 355 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 237 10504064820000000000000000000000000000000000000000000000000000000000000000000000000 25845779416847779723367768451656604772931875705363540056965809913582515337402196322 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 271 at hi
    interval_cases t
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
    · exact row269
    · exact row270
    · exact row271
theorem threshold272 : threshold 272 = 354 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one272 : dimension 272 ≤ threshold 272 + 1 := by
  rw [threshold272]
  exact dimension_le tree272
end TreeAudit.Fixed272

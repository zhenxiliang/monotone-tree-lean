import TreeAudit.Grid279Row245
import TreeAudit.Grid279Row250
import TreeAudit.Grid279Row255
import TreeAudit.Grid279Row260
import TreeAudit.Grid279Row265
import TreeAudit.Grid279Row270
import TreeAudit.Grid279Row275
import TreeAudit.Grid279Row277
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed279
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree279 : Embeds 279 364 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 244 10682472200000000000000000000000000000000000000000000000000000000000000000000000000 26299406063774120019638506904563355785698095359323676478301815856385253654091275934 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 278 at hi
    interval_cases t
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
    · exact row276
    · exact row277
    · exact row278
theorem threshold279 : threshold 279 = 363 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one279 : dimension 279 ≤ threshold 279 + 1 := by
  rw [threshold279]
  exact dimension_le tree279
end TreeAudit.Fixed279

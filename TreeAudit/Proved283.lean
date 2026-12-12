import TreeAudit.Grid283Row249
import TreeAudit.Grid283Row254
import TreeAudit.Grid283Row259
import TreeAudit.Grid283Row264
import TreeAudit.Grid283Row269
import TreeAudit.Grid283Row274
import TreeAudit.Grid283Row279
import TreeAudit.Grid283Row281
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed283
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree283 : Embeds 283 369 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 248 10814079200000000000000000000000000000000000000000000000000000000000000000000000000 26635558204279491167077310631905662374634089172755680455200272329943136106165549635 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 282 at hi
    interval_cases t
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
    · exact row279
    · exact row280
    · exact row281
    · exact row282
theorem threshold283 : threshold 283 = 368 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one283 : dimension 283 ≤ threshold 283 + 1 := by
  rw [threshold283]
  exact dimension_le tree283
end TreeAudit.Fixed283

import TreeAudit.Grid286Row251
import TreeAudit.Grid286Row256
import TreeAudit.Grid286Row261
import TreeAudit.Grid286Row266
import TreeAudit.Grid286Row271
import TreeAudit.Grid286Row276
import TreeAudit.Grid286Row281
import TreeAudit.Grid286Row284
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed286
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree286 : Embeds 286 373 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 250 11001240820000000000000000000000000000000000000000000000000000000000000000000000000 27113435230390811626723622504068431039840379059166829238443481182399060502336258265 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 285 at hi
    interval_cases t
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
    · exact row283
    · exact row284
    · exact row285
theorem threshold286 : threshold 286 = 372 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one286 : dimension 286 ≤ threshold 286 + 1 := by
  rw [threshold286]
  exact dimension_le tree286
end TreeAudit.Fixed286

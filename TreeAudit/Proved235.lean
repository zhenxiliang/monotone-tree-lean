import TreeAudit.Grid235Row202
import TreeAudit.Grid235Row207
import TreeAudit.Grid235Row212
import TreeAudit.Grid235Row217
import TreeAudit.Grid235Row222
import TreeAudit.Grid235Row227
import TreeAudit.Grid235Row231
import TreeAudit.Grid235Row233
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed235
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree235 : Embeds 235 307 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 201 9192172960000000000000000000000000000000000000000000000000000000000000000000000000 22518848110801031163307034171089953500114567884822720674574617758052951476601243911 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 234 at hi
    interval_cases t
    · exact row202
    · exact row203
    · exact row204
    · exact row205
    · exact row206
    · exact row207
    · exact row208
    · exact row209
    · exact row210
    · exact row211
    · exact row212
    · exact row213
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
theorem threshold235 : threshold 235 = 306 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one235 : dimension 235 ≤ threshold 235 + 1 := by
  rw [threshold235]
  exact dimension_le tree235
end TreeAudit.Fixed235

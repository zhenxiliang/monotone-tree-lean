import TreeAudit.Grid249Row216
import TreeAudit.Grid249Row221
import TreeAudit.Grid249Row226
import TreeAudit.Grid249Row231
import TreeAudit.Grid249Row236
import TreeAudit.Grid249Row241
import TreeAudit.Grid249Row245
import TreeAudit.Grid249Row247
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed249
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree249 : Embeds 249 325 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 215 9624542150000000000000000000000000000000000000000000000000000000000000000000000000 23613883384552525750529127446022337104298129074655057721812018962708243002288101259 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 248 at hi
    interval_cases t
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
theorem threshold249 : threshold 249 = 324 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one249 : dimension 249 ≤ threshold 249 + 1 := by
  rw [threshold249]
  exact dimension_le tree249
end TreeAudit.Fixed249

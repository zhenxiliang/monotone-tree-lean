import TreeAudit.Grid245Row212
import TreeAudit.Grid245Row217
import TreeAudit.Grid245Row222
import TreeAudit.Grid245Row227
import TreeAudit.Grid245Row232
import TreeAudit.Grid245Row237
import TreeAudit.Grid245Row241
import TreeAudit.Grid245Row243
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed245
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree245 : Embeds 245 320 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 211 9495208130000000000000000000000000000000000000000000000000000000000000000000000000 23285113629569691118617592729896562437530976459569222999859200533287965885136987985 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 244 at hi
    interval_cases t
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
theorem threshold245 : threshold 245 = 319 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one245 : dimension 245 ≤ threshold 245 + 1 := by
  rw [threshold245]
  exact dimension_le tree245
end TreeAudit.Fixed245

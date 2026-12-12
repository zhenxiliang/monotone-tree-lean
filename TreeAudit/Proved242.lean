import TreeAudit.Grid242Row208
import TreeAudit.Grid242Row213
import TreeAudit.Grid242Row218
import TreeAudit.Grid242Row223
import TreeAudit.Grid242Row228
import TreeAudit.Grid242Row233
import TreeAudit.Grid242Row238
import TreeAudit.Grid242Row240
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed242
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree242 : Embeds 242 316 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 207 9502930990000000000000000000000000000000000000000000000000000000000000000000000000 23306224733668525604299890173167240239812052535867980271439020059880310676832584887 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 241 at hi
    interval_cases t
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
    · exact row235
    · exact row236
    · exact row237
    · exact row238
    · exact row239
    · exact row240
    · exact row241
theorem threshold242 : threshold 242 = 315 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one242 : dimension 242 ≤ threshold 242 + 1 := by
  rw [threshold242]
  exact dimension_le tree242
end TreeAudit.Fixed242

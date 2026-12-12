import TreeAudit.Grid228Row196
import TreeAudit.Grid228Row201
import TreeAudit.Grid228Row206
import TreeAudit.Grid228Row211
import TreeAudit.Grid228Row216
import TreeAudit.Grid228Row221
import TreeAudit.Grid228Row225
import TreeAudit.Grid228Row227
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed228
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree228 : Embeds 228 298 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 195 8884957710000000000000000000000000000000000000000000000000000000000000000000000000 21744528669938999468349764166535062728150402837142033073421167748629565448589097515 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 227 at hi
    interval_cases t
    · exact row196
    · exact row197
    · exact row198
    · exact row199
    · exact row200
    · exact row201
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
theorem threshold228 : threshold 228 = 297 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one228 : dimension 228 ≤ threshold 228 + 1 := by
  rw [threshold228]
  exact dimension_le tree228
end TreeAudit.Fixed228

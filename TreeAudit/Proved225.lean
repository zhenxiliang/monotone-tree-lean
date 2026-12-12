import TreeAudit.Grid225Row192
import TreeAudit.Grid225Row197
import TreeAudit.Grid225Row202
import TreeAudit.Grid225Row207
import TreeAudit.Grid225Row212
import TreeAudit.Grid225Row217
import TreeAudit.Grid225Row221
import TreeAudit.Grid225Row223
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed225
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree225 : Embeds 225 294 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 191 8891895060000000000000000000000000000000000000000000000000000000000000000000000000 21762791135758394171254598433780073405865753502914560076042928032676967471212740453 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 224 at hi
    interval_cases t
    · exact row192
    · exact row193
    · exact row194
    · exact row195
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
theorem threshold225 : threshold 225 = 293 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one225 : dimension 225 ≤ threshold 225 + 1 := by
  rw [threshold225]
  exact dimension_le tree225
end TreeAudit.Fixed225

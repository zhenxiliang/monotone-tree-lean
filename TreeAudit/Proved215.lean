import TreeAudit.Grid215Row176
import TreeAudit.Grid215Row182
import TreeAudit.Grid215Row188
import TreeAudit.Grid215Row194
import TreeAudit.Grid215Row200
import TreeAudit.Grid215Row206
import TreeAudit.Grid215Row211
import TreeAudit.Grid215Row213
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed215
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree215 : Embeds 215 281 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 175 8667062110000000000000000000000000000000000000000000000000000000000000000000000000 21195817793156597150927033267468389000625759612821612563156553171244963563397818548 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 214 at hi
    interval_cases t
    · exact row176
    · exact row177
    · exact row178
    · exact row179
    · exact row180
    · exact row181
    · exact row182
    · exact row183
    · exact row184
    · exact row185
    · exact row186
    · exact row187
    · exact row188
    · exact row189
    · exact row190
    · exact row191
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
theorem threshold215 : threshold 215 = 280 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one215 : dimension 215 ≤ threshold 215 + 1 := by
  rw [threshold215]
  exact dimension_le tree215
end TreeAudit.Fixed215

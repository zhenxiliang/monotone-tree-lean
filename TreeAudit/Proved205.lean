import TreeAudit.Grid205Row167
import TreeAudit.Grid205Row173
import TreeAudit.Grid205Row179
import TreeAudit.Grid205Row185
import TreeAudit.Grid205Row191
import TreeAudit.Grid205Row197
import TreeAudit.Grid205Row201
import TreeAudit.Grid205Row203
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed205
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree205 : Embeds 205 268 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 166 8236710980000000000000000000000000000000000000000000000000000000000000000000000000 20111230054357473454868432959402088155246452835343573453011030718823795839955833009 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 204 at hi
    interval_cases t
    · exact row167
    · exact row168
    · exact row169
    · exact row170
    · exact row171
    · exact row172
    · exact row173
    · exact row174
    · exact row175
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
theorem threshold205 : threshold 205 = 267 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one205 : dimension 205 ≤ threshold 205 + 1 := by
  rw [threshold205]
  exact dimension_le tree205
end TreeAudit.Fixed205

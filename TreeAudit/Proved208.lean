import TreeAudit.Grid208Row176
import TreeAudit.Grid208Row182
import TreeAudit.Grid208Row188
import TreeAudit.Grid208Row194
import TreeAudit.Grid208Row200
import TreeAudit.Grid208Row205
import TreeAudit.Grid208Row207
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed208
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree208 : Embeds 208 272 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 175 8208084040000000000000000000000000000000000000000000000000000000000000000000000000 20041098214442443996405257196249331700390169102660193425004881100549117820107803125 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 207 at hi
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
theorem threshold208 : threshold 208 = 271 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one208 : dimension 208 ≤ threshold 208 + 1 := by
  rw [threshold208]
  exact dimension_le tree208
end TreeAudit.Fixed208

import TreeAudit.Grid212Row168
import TreeAudit.Grid212Row174
import TreeAudit.Grid212Row180
import TreeAudit.Grid212Row186
import TreeAudit.Grid212Row192
import TreeAudit.Grid212Row198
import TreeAudit.Grid212Row203
import TreeAudit.Grid212Row207
import TreeAudit.Grid212Row210
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed212
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree212 : Embeds 212 277 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 167 8684109500000000000000000000000000000000000000000000000000000000000000000000000000 21239721407106325566654798991606328358162726415188443045859704859512955435671841859 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 211 at hi
    interval_cases t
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
    · exact row205
    · exact row206
    · exact row207
    · exact row208
    · exact row209
    · exact row210
    · exact row211
theorem threshold212 : threshold 212 = 276 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one212 : dimension 212 ≤ threshold 212 + 1 := by
  rw [threshold212]
  exact dimension_le tree212
end TreeAudit.Fixed212

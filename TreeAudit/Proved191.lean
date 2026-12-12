import TreeAudit.Grid191Row154
import TreeAudit.Grid191Row160
import TreeAudit.Grid191Row166
import TreeAudit.Grid191Row172
import TreeAudit.Grid191Row178
import TreeAudit.Grid191Row184
import TreeAudit.Grid191Row188
import TreeAudit.Grid191Row190
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed191
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree191 : Embeds 191 250 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 153 7755898910000000000000000000000000000000000000000000000000000000000000000000000000 18904873294164034202526233143784228001793362576801159585905494204448301784843040232 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 190 at hi
    interval_cases t
    · exact row154
    · exact row155
    · exact row156
    · exact row157
    · exact row158
    · exact row159
    · exact row160
    · exact row161
    · exact row162
    · exact row163
    · exact row164
    · exact row165
    · exact row166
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
theorem threshold191 : threshold 191 = 249 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one191 : dimension 191 ≤ threshold 191 + 1 := by
  rw [threshold191]
  exact dimension_le tree191
end TreeAudit.Fixed191

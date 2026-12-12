import TreeAudit.Grid188Row153
import TreeAudit.Grid188Row159
import TreeAudit.Grid188Row165
import TreeAudit.Grid188Row171
import TreeAudit.Grid188Row177
import TreeAudit.Grid188Row183
import TreeAudit.Grid188Row186
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed188
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree188 : Embeds 188 246 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 152 7640675580000000000000000000000000000000000000000000000000000000000000000000000000 18616822080936042165975924254850834764587574012503519465175825638089606443529496633 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 187 at hi
    interval_cases t
    · exact row153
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
theorem threshold188 : threshold 188 = 245 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one188 : dimension 188 ≤ threshold 188 + 1 := by
  rw [threshold188]
  exact dimension_le tree188
end TreeAudit.Fixed188

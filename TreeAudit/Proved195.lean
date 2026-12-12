import TreeAudit.Grid195Row149
import TreeAudit.Grid195Row155
import TreeAudit.Grid195Row161
import TreeAudit.Grid195Row167
import TreeAudit.Grid195Row173
import TreeAudit.Grid195Row179
import TreeAudit.Grid195Row184
import TreeAudit.Grid195Row188
import TreeAudit.Grid195Row191
import TreeAudit.Grid195Row193
import TreeAudit.Grid195Row194
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed195
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree195 : Embeds 195 255 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 148 8139762070000000000000000000000000000000000000000000000000000000000000000000000000 19869611761076802021912850473169820903520006525472142562912845903091602960775143474 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 194 at hi
    interval_cases t
    · exact row149
    · exact row150
    · exact row151
    · exact row152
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
    · exact row188
    · exact row189
    · exact row190
    · exact row191
    · exact row192
    · exact row193
    · exact row194
theorem threshold195 : threshold 195 = 254 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one195 : dimension 195 ≤ threshold 195 + 1 := by
  rw [threshold195]
  exact dimension_le tree195
end TreeAudit.Fixed195

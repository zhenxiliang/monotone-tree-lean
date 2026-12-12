import TreeAudit.Grid181Row145
import TreeAudit.Grid181Row151
import TreeAudit.Grid181Row157
import TreeAudit.Grid181Row163
import TreeAudit.Grid181Row169
import TreeAudit.Grid181Row175
import TreeAudit.Grid181Row178
import TreeAudit.Grid181Row179
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed181
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree181 : Embeds 181 237 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 144 7398056290000000000000000000000000000000000000000000000000000000000000000000000000 18009199502307599055832278296861090443306699400254241099456867722589181007382604486 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 180 at hi
    interval_cases t
    · exact row145
    · exact row146
    · exact row147
    · exact row148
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
theorem threshold181 : threshold 181 = 236 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one181 : dimension 181 ≤ threshold 181 + 1 := by
  rw [threshold181]
  exact dimension_le tree181
end TreeAudit.Fixed181

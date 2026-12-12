import TreeAudit.Grid171Row132
import TreeAudit.Grid171Row138
import TreeAudit.Grid171Row144
import TreeAudit.Grid171Row150
import TreeAudit.Grid171Row156
import TreeAudit.Grid171Row161
import TreeAudit.Grid171Row165
import TreeAudit.Grid171Row168
import TreeAudit.Grid171Row169
import TreeAudit.Grid171Row170
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed171
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree171 : Embeds 171 224 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 131 7036202240000000000000000000000000000000000000000000000000000000000000000000000000 17106001527572119977716426954593614347302442606250494340775564312571374296557223589 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 170 at hi
    interval_cases t
    · exact row132
    · exact row133
    · exact row134
    · exact row135
    · exact row136
    · exact row137
    · exact row138
    · exact row139
    · exact row140
    · exact row141
    · exact row142
    · exact row143
    · exact row144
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
theorem threshold171 : threshold 171 = 223 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one171 : dimension 171 ≤ threshold 171 + 1 := by
  rw [threshold171]
  exact dimension_le tree171
end TreeAudit.Fixed171

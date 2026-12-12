import TreeAudit.Grid178Row138
import TreeAudit.Grid178Row144
import TreeAudit.Grid178Row150
import TreeAudit.Grid178Row156
import TreeAudit.Grid178Row162
import TreeAudit.Grid178Row168
import TreeAudit.Grid178Row172
import TreeAudit.Grid178Row175
import TreeAudit.Grid178Row176
import TreeAudit.Grid178Row177
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed178
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree178 : Embeds 178 233 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 137 7337052860000000000000000000000000000000000000000000000000000000000000000000000000 17857653309432401694058788736795112742939935019253048806897264447300339226602129795 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 177 at hi
    interval_cases t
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
    · exact row171
    · exact row172
    · exact row173
    · exact row174
    · exact row175
    · exact row176
    · exact row177
theorem threshold178 : threshold 178 = 232 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one178 : dimension 178 ≤ threshold 178 + 1 := by
  rw [threshold178]
  exact dimension_le tree178
end TreeAudit.Fixed178

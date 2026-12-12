import TreeAudit.Grid157Row125
import TreeAudit.Grid157Row131
import TreeAudit.Grid157Row137
import TreeAudit.Grid157Row143
import TreeAudit.Grid157Row149
import TreeAudit.Grid157Row153
import TreeAudit.Grid157Row155
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed157
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree157 : Embeds 157 206 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 124 6457101600000000000000000000000000000000000000000000000000000000000000000000000000 15664868788054194291396222556033128463589340530474873267148622401198909652355563862 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 156 at hi
    interval_cases t
    · exact row125
    · exact row126
    · exact row127
    · exact row128
    · exact row129
    · exact row130
    · exact row131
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
theorem threshold157 : threshold 157 = 205 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one157 : dimension 157 ≤ threshold 157 + 1 := by
  rw [threshold157]
  exact dimension_le tree157
end TreeAudit.Fixed157

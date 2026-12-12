import TreeAudit.Grid161Row123
import TreeAudit.Grid161Row129
import TreeAudit.Grid161Row135
import TreeAudit.Grid161Row141
import TreeAudit.Grid161Row147
import TreeAudit.Grid161Row152
import TreeAudit.Grid161Row156
import TreeAudit.Grid161Row159
import TreeAudit.Grid161Row160
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed161
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree161 : Embeds 161 211 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 122 6731388460000000000000000000000000000000000000000000000000000000000000000000000000 16346730231479459084782482719302397430637411545711324977318292691642560956075043491 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 160 at hi
    interval_cases t
    · exact row123
    · exact row124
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
    · exact row157
    · exact row158
    · exact row159
    · exact row160
theorem threshold161 : threshold 161 = 210 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one161 : dimension 161 ≤ threshold 161 + 1 := by
  rw [threshold161]
  exact dimension_le tree161
end TreeAudit.Fixed161

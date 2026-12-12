import TreeAudit.Grid168Row128
import TreeAudit.Grid168Row134
import TreeAudit.Grid168Row140
import TreeAudit.Grid168Row146
import TreeAudit.Grid168Row152
import TreeAudit.Grid168Row157
import TreeAudit.Grid168Row161
import TreeAudit.Grid168Row164
import TreeAudit.Grid168Row166
import TreeAudit.Grid168Row167
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed168
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree168 : Embeds 168 220 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 127 7002900070000000000000000000000000000000000000000000000000000000000000000000000000 17022843543920526122118559573338791044900979365262693030004686881485451375216287415 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 167 at hi
    interval_cases t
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
    · exact row161
    · exact row162
    · exact row163
    · exact row164
    · exact row165
    · exact row166
    · exact row167
theorem threshold168 : threshold 168 = 219 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one168 : dimension 168 ≤ threshold 168 + 1 := by
  rw [threshold168]
  exact dimension_le tree168
end TreeAudit.Fixed168

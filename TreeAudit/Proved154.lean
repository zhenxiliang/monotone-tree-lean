import TreeAudit.Grid154Row117
import TreeAudit.Grid154Row123
import TreeAudit.Grid154Row129
import TreeAudit.Grid154Row135
import TreeAudit.Grid154Row141
import TreeAudit.Grid154Row145
import TreeAudit.Grid154Row149
import TreeAudit.Grid154Row151
import TreeAudit.Grid154Row152
import TreeAudit.Grid154Row153
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed154
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree154 : Embeds 154 202 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 116 6384083630000000000000000000000000000000000000000000000000000000000000000000000000 15484893058069715393828947067631964674723283977821909718633793333209231125671937575 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 153 at hi
    interval_cases t
    · exact row117
    · exact row118
    · exact row119
    · exact row120
    · exact row121
    · exact row122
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
theorem threshold154 : threshold 154 = 201 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one154 : dimension 154 ≤ threshold 154 + 1 := by
  rw [threshold154]
  exact dimension_le tree154
end TreeAudit.Fixed154

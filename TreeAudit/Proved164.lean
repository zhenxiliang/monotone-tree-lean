import TreeAudit.Grid164Row131
import TreeAudit.Grid164Row137
import TreeAudit.Grid164Row143
import TreeAudit.Grid164Row149
import TreeAudit.Grid164Row155
import TreeAudit.Grid164Row160
import TreeAudit.Grid164Row162
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed164
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree164 : Embeds 164 215 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 130 6752429770000000000000000000000000000000000000000000000000000000000000000000000000 16400213091626912606599779402196141674581021924916426135593376127132194395107635886 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 163 at hi
    interval_cases t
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
theorem threshold164 : threshold 164 = 214 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one164 : dimension 164 ≤ threshold 164 + 1 := by
  rw [threshold164]
  exact dimension_le tree164
end TreeAudit.Fixed164

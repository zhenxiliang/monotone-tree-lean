import TreeAudit.Grid184Row148
import TreeAudit.Grid184Row154
import TreeAudit.Grid184Row160
import TreeAudit.Grid184Row166
import TreeAudit.Grid184Row172
import TreeAudit.Grid184Row178
import TreeAudit.Grid184Row181
import TreeAudit.Grid184Row183
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed184
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree184 : Embeds 184 241 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 147 7452753770000000000000000000000000000000000000000000000000000000000000000000000000 18146641591310412828221910493456296624725934490105888490730616014766811881638453472 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 183 at hi
    interval_cases t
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
    · exact row181
    · exact row182
    · exact row183
theorem threshold184 : threshold 184 = 240 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one184 : dimension 184 ≤ threshold 184 + 1 := by
  rw [threshold184]
  exact dimension_le tree184
end TreeAudit.Fixed184

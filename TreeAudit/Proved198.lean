import TreeAudit.Grid198Row160
import TreeAudit.Grid198Row166
import TreeAudit.Grid198Row172
import TreeAudit.Grid198Row178
import TreeAudit.Grid198Row184
import TreeAudit.Grid198Row190
import TreeAudit.Grid198Row194
import TreeAudit.Grid198Row196
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed198
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree198 : Embeds 198 259 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 159 8061685010000000000000000000000000000000000000000000000000000000000000000000000000 19672250423741035967831991259066284870309873259872208528637628050019566573841912468 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 197 at hi
    interval_cases t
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
    · exact row195
    · exact row196
    · exact row197
theorem threshold198 : threshold 198 = 258 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one198 : dimension 198 ≤ threshold 198 + 1 := by
  rw [threshold198]
  exact dimension_le tree198
end TreeAudit.Fixed198

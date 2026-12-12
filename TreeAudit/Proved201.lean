import TreeAudit.Grid201Row169
import TreeAudit.Grid201Row175
import TreeAudit.Grid201Row181
import TreeAudit.Grid201Row187
import TreeAudit.Grid201Row193
import TreeAudit.Grid201Row198
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed201
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree201 : Embeds 201 263 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 168 8036257360000000000000000000000000000000000000000000000000000000000000000000000000 19607835366712978784302555058838592856060513712049209523110924143629032415064428058 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 200 at hi
    interval_cases t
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
    · exact row198
    · exact row199
    · exact row200
theorem threshold201 : threshold 201 = 262 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one201 : dimension 201 ≤ threshold 201 + 1 := by
  rw [threshold201]
  exact dimension_le tree201
end TreeAudit.Fixed201

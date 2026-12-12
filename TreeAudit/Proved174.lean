import TreeAudit.Grid174Row139
import TreeAudit.Grid174Row145
import TreeAudit.Grid174Row151
import TreeAudit.Grid174Row157
import TreeAudit.Grid174Row163
import TreeAudit.Grid174Row168
import TreeAudit.Grid174Row171
import TreeAudit.Grid174Row172
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed174
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree174 : Embeds 174 228 := by
  refine CommonBand.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 138 7097909810000000000000000000000000000000000000000000000000000000000000000000000000 17260845926079017533936042626259042017541625182942908912690474763580703211967000939 (by decide +kernel) ?_
  · intro t lo hi
    change t ≤ 173 at hi
    interval_cases t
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
theorem threshold174 : threshold 174 = 227 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one174 : dimension 174 ≤ threshold 174 + 1 := by
  rw [threshold174]
  exact dimension_le tree174
end TreeAudit.Fixed174

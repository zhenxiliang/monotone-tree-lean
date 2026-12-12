import TreeAudit.Grid151Row60
import TreeAudit.Grid151Row76
import TreeAudit.Grid151Row92
import TreeAudit.Grid151Row108
import TreeAudit.Grid151Row124
import TreeAudit.Grid151Row134
import TreeAudit.Grid151Row142
import TreeAudit.Grid151Row148
import TreeAudit.Grid151Row150
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed151
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree151 : Embeds 151 198 := by
  refine Reverse.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 60 (by decide +kernel) ?_ ?_
  · intro t lo hi
    change 26 ≤ t at lo
    interval_cases t <;> decide +kernel
  · intro t lo hi
    change t ≤ 150 at hi
    interval_cases t
    · exact row60
    · exact row61
    · exact row62
    · exact row63
    · exact row64
    · exact row65
    · exact row66
    · exact row67
    · exact row68
    · exact row69
    · exact row70
    · exact row71
    · exact row72
    · exact row73
    · exact row74
    · exact row75
    · exact row76
    · exact row77
    · exact row78
    · exact row79
    · exact row80
    · exact row81
    · exact row82
    · exact row83
    · exact row84
    · exact row85
    · exact row86
    · exact row87
    · exact row88
    · exact row89
    · exact row90
    · exact row91
    · exact row92
    · exact row93
    · exact row94
    · exact row95
    · exact row96
    · exact row97
    · exact row98
    · exact row99
    · exact row100
    · exact row101
    · exact row102
    · exact row103
    · exact row104
    · exact row105
    · exact row106
    · exact row107
    · exact row108
    · exact row109
    · exact row110
    · exact row111
    · exact row112
    · exact row113
    · exact row114
    · exact row115
    · exact row116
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
theorem threshold151 : threshold 151 = 197 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one151 : dimension 151 ≤ threshold 151 + 1 := by
  rw [threshold151]
  exact dimension_le tree151
end TreeAudit.Fixed151

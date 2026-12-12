import TreeAudit.Grid127Row50
import TreeAudit.Grid127Row66
import TreeAudit.Grid127Row82
import TreeAudit.Grid127Row98
import TreeAudit.Grid127Row110
import TreeAudit.Grid127Row118
import TreeAudit.Grid127Row123
import TreeAudit.Grid127Row125
import TreeAudit.Grid127Row126
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed127
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree127 : Embeds 127 167 := by
  refine Reverse.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 50 (by decide +kernel) ?_ ?_
  · intro t lo hi
    change 23 ≤ t at lo
    interval_cases t <;> decide +kernel
  · intro t lo hi
    change t ≤ 126 at hi
    interval_cases t
    · exact row50
    · exact row51
    · exact row52
    · exact row53
    · exact row54
    · exact row55
    · exact row56
    · exact row57
    · exact row58
    · exact row59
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
theorem threshold127 : threshold 127 = 166 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one127 : dimension 127 ≤ threshold 127 + 1 := by
  rw [threshold127]
  exact dimension_le tree127
end TreeAudit.Fixed127

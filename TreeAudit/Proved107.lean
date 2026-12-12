import TreeAudit.Grid107Row43
import TreeAudit.Grid107Row67
import TreeAudit.Grid107Row90
import TreeAudit.Grid107Row101
import TreeAudit.Grid107Row105
import TreeAudit.Grid107Row106
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed107
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree107 : Embeds 107 141 := by
  refine GridCalc.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 43 (by decide +kernel) ?_ ?_
  · intro t lo hi
    change 19 ≤ t at lo
    interval_cases t <;> decide +kernel
  · intro t lo hi
    change t ≤ 106 at hi
    interval_cases t
    · exact row43
    · exact row44
    · exact row45
    · exact row46
    · exact row47
    · exact row48
    · exact row49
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
theorem threshold107 : threshold 107 = 140 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one107 : dimension 107 ≤ threshold 107 + 1 := by
  rw [threshold107]
  exact dimension_le tree107
end TreeAudit.Fixed107

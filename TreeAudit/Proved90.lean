import TreeAudit.Grid90Row37
import TreeAudit.Grid90Row61
import TreeAudit.Grid90Row80
import TreeAudit.Grid90Row87
import TreeAudit.Grid90Row88
import TreeAudit.Grid90Row89
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed90
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree90 : Embeds 90 119 := by
  refine GridCalc.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 37 (by decide +kernel) ?_ ?_
  · intro t lo hi
    change 14 ≤ t at lo
    interval_cases t <;> decide +kernel
  · intro t lo hi
    change t ≤ 89 at hi
    interval_cases t
    · exact row37
    · exact row38
    · exact row39
    · exact row40
    · exact row41
    · exact row42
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
theorem threshold90 : threshold 90 = 118 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one90 : dimension 90 ≤ threshold 90 + 1 := by
  rw [threshold90]
  exact dimension_le tree90
end TreeAudit.Fixed90

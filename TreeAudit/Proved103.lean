import TreeAudit.Grid103Row41
import TreeAudit.Grid103Row57
import TreeAudit.Grid103Row73
import TreeAudit.Grid103Row87
import TreeAudit.Grid103Row95
import TreeAudit.Grid103Row100
import TreeAudit.Grid103Row101
import TreeAudit.Grid103Row102
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed103
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree103 : Embeds 103 136 := by
  refine Reverse.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 41 (by decide +kernel) ?_ ?_
  · intro t lo hi
    change 19 ≤ t at lo
    interval_cases t <;> decide +kernel
  · intro t lo hi
    change t ≤ 102 at hi
    interval_cases t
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
theorem threshold103 : threshold 103 = 135 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one103 : dimension 103 ≤ threshold 103 + 1 := by
  rw [threshold103]
  exact dimension_le tree103
end TreeAudit.Fixed103

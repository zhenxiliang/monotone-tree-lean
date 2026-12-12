import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
import TreeAudit.Grid70Row29
import TreeAudit.Grid70Row37
import TreeAudit.Grid70Row45
import TreeAudit.Grid70Row51
import TreeAudit.Grid70Row56
import TreeAudit.Grid70Row60
import TreeAudit.Grid70Row62
import TreeAudit.Grid70Row64
import TreeAudit.Grid70Row66
import TreeAudit.Grid70Row67
import TreeAudit.Grid70Row68
import TreeAudit.Grid70Row69
namespace TreeAudit.Fixed70
open TreeAudit.GridCalc
set_option maxHeartbeats 200000000
set_option maxRecDepth 42000
theorem tree70 : Embeds 70 93 := by
  refine GridCalc.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 29 (by decide +kernel) ?_ ?_
  · intro t lo hi
    change 12 ≤ t at lo
    interval_cases t <;> decide +kernel
  · intro t lo hi
    change t ≤ 69 at hi
    interval_cases t
    · exact row29
    · exact row30
    · exact row31
    · exact row32
    · exact row33
    · exact row34
    · exact row35
    · exact row36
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
theorem one70 : dimension 70 ≤ threshold 70 + 1 := by
  rw [Cutoffs.depth70]
  exact dimension_le tree70
end TreeAudit.Fixed70

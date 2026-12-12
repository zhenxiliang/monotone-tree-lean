import TreeAudit.Grid66Row27
import TreeAudit.Grid66Row43
import TreeAudit.Grid66Row55
import TreeAudit.Grid66Row61
import TreeAudit.Grid66Row63
import TreeAudit.Grid66Row64
import TreeAudit.Grid66Row65
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed66
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree66 : Embeds 66 88 := by
  refine GridCalc.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 27 (by decide +kernel) ?_ ?_
  · intro t lo hi
    change 12 ≤ t at lo
    interval_cases t <;> decide +kernel
  · intro t lo hi
    change t ≤ 65 at hi
    interval_cases t
    · exact row27
    · exact row28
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
theorem threshold66 : threshold 66 = 87 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one66 : dimension 66 ≤ threshold 66 + 1 := by
  rw [threshold66]
  exact dimension_le tree66
end TreeAudit.Fixed66

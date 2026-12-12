import TreeAudit.Grid63Row26
import TreeAudit.Grid63Row50
import TreeAudit.Grid63Row57
import TreeAudit.Grid63Row59
import TreeAudit.Grid63Row60
import TreeAudit.Grid63Row61
import TreeAudit.Grid63Row62
import Mathlib.Tactic.IntervalCases
import TreeAudit.Cutoffs
namespace TreeAudit.Fixed63
open TreeAudit.TauCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem tree63 : Embeds 63 84 := by
  refine TauCalc.done (c:=cuts) checked init_ok (by decide +kernel) (by decide +kernel)
    mass_ok 26 (by decide +kernel) ?_ ?_
  · intro t lo hi
    change 11 ≤ t at lo
    interval_cases t <;> decide +kernel
  · intro t lo hi
    change t ≤ 62 at hi
    interval_cases t
    · exact row26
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
theorem threshold63 : threshold 63 = 83 :=
  Cutoffs.test _ _ (by decide) (by decide +kernel) (by decide +kernel)
theorem one63 : dimension 63 ≤ threshold 63 + 1 := by
  rw [threshold63]
  exact dimension_le tree63
end TreeAudit.Fixed63

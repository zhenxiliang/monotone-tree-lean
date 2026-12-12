import TreeAudit.Check60Part000
import TreeAudit.Check60Part001
import TreeAudit.Check60Part002
import TreeAudit.Check60Part003
import TreeAudit.Check60Part004
import TreeAudit.Check60Part005
import TreeAudit.Check60Part006
import TreeAudit.Check60Part007
import TreeAudit.Check60Part008
import TreeAudit.Check60Part009
import TreeAudit.Check60Part010
import TreeAudit.Check60Part011
import TreeAudit.Check60Part012
import TreeAudit.Check60Part013
import TreeAudit.Check60Part014
import TreeAudit.Check60Part015
import TreeAudit.Check60Part016
import TreeAudit.Check60Part017
import TreeAudit.Check60Part018
import TreeAudit.Check60Part019
import TreeAudit.Check60Part020
import TreeAudit.Check60Part021
import TreeAudit.Check60Part022
import TreeAudit.Check60Part023
import TreeAudit.Check60Part024
import TreeAudit.Check60Part025
import TreeAudit.Check60Part026
import TreeAudit.Check60Part027
import TreeAudit.Check60Part028
import TreeAudit.Check60Part029
import TreeAudit.Check60Part030
import TreeAudit.Check60Part031
import TreeAudit.Check60Part032
import Mathlib.Tactic.IntervalCases
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.TauCalc (Cell)
set_option maxRecDepth 52000
set_option maxHeartbeats 180000000
theorem regular24 : regular 24 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 24 0 = true) m)
  · exact pass24_1
theorem regular25 : regular 25 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 25 0 = true) m)
  · exact pass25_1
theorem regular26 : regular 26 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 26 0 = true) m)
  · exact pass26_1
theorem regular27 : regular 27 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 27 0 = true) m)
  · exact pass27_1
theorem regular28 : regular 28 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 28 0 = true) m)
  · exact pass28_1
theorem regular29 : regular 29 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 29 0 = true) m)
  · exact pass29_1
theorem regular30 : regular 30 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 30 0 = true) m)
  · exact pass30_1
theorem regular31 : regular 31 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 31 0 = true) m)
  · exact pass31_1
theorem regular32 : regular 32 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 32 0 = true) m)
  · exact pass32_1
theorem regular33 : regular 33 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 33 0 = true) m)
  · exact pass33_1
theorem regular34 : regular 34 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 34 0 = true) m)
  · exact pass34_1
theorem regular35 : regular 35 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 35 0 = true) m)
  · exact pass35_1
theorem regular36 : regular 36 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 36 0 = true) m)
  · exact pass36_1
theorem regular37 : regular 37 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 37 0 = true) m)
  · exact pass37_1
theorem regular38 : regular 38 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 38 0 = true) m)
  · exact pass38_1
theorem regular39 : regular 39 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 39 0 = true) m)
  · exact pass39_1
theorem regular40 : regular 40 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 40 0 = true) m)
  · exact pass40_1
theorem regular41 : regular 41 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 41 0 = true) m)
  · exact pass41_1
theorem regular42 : regular 42 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 42 0 = true) m)
  · exact pass42_1
theorem regular43 : regular 43 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 43 0 = true) m)
  · exact pass43_1
theorem regular44 : regular 44 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 44 0 = true) m)
  · exact pass44_1
theorem regular45 : regular 45 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact False.elim ((by decide +kernel : ¬ data.marked 45 0 = true) m)
  · exact pass45_1
theorem regular46 : regular 46 := by
  intro l h m
  change l ≤ 1 at h
  interval_cases l
  · exact pass46_0
  · exact pass46_1
theorem regular47 : regular 47 := by
  intro l h m
  change l ≤ 2 at h
  interval_cases l
  · exact pass47_0
  · exact pass47_1
  · exact pass47_2
theorem regular48 : regular 48 := by
  intro l h m
  change l ≤ 2 at h
  interval_cases l
  · exact pass48_0
  · exact pass48_1
  · exact pass48_2
theorem regular49 : regular 49 := by
  intro l h m
  change l ≤ 2 at h
  interval_cases l
  · exact pass49_0
  · exact pass49_1
  · exact pass49_2
theorem regular50 : regular 50 := by
  intro l h m
  change l ≤ 2 at h
  interval_cases l
  · exact pass50_0
  · exact pass50_1
  · exact pass50_2
theorem regular51 : regular 51 := by
  intro l h m
  change l ≤ 2 at h
  interval_cases l
  · exact pass51_0
  · exact pass51_1
  · exact pass51_2
theorem regular52 : regular 52 := by
  intro l h m
  change l ≤ 2 at h
  interval_cases l
  · exact pass52_0
  · exact pass52_1
  · exact pass52_2
theorem regular53 : regular 53 := by
  intro l h m
  change l ≤ 2 at h
  interval_cases l
  · exact pass53_0
  · exact pass53_1
  · exact pass53_2
theorem regular54 : regular 54 := by
  intro l h m
  change l ≤ 2 at h
  interval_cases l
  · exact pass54_0
  · exact pass54_1
  · exact pass54_2
theorem regular55 : regular 55 := by
  intro l h m
  change l ≤ 3 at h
  interval_cases l
  · exact pass55_0
  · exact pass55_1
  · exact pass55_2
  · exact pass55_3
theorem regular56 : regular 56 := by
  intro l h m
  change l ≤ 3 at h
  interval_cases l
  · exact pass56_0
  · exact pass56_1
  · exact pass56_2
  · exact pass56_3
theorem regular57 : regular 57 := by
  intro l h m
  change l ≤ 5 at h
  interval_cases l
  · exact pass57_0
  · exact pass57_1
  · exact pass57_2
  · exact pass57_3
  · exact pass57_4
  · exact pass57_5
theorem regular58 : regular 58 := by
  intro l h m
  change l ≤ 13 at h
  interval_cases l
  · exact pass58_0
  · exact False.elim ((by decide +kernel : ¬ data.marked 58 1 = true) m)
  · exact pass58_2
  · exact pass58_3
  · exact pass58_4
  · exact pass58_5
  · exact pass58_6
  · exact pass58_7
  · exact pass58_8
  · exact pass58_9
  · exact pass58_10
  · exact pass58_11
  · exact pass58_12
  · exact pass58_13
theorem regular_all (t : ℕ) (lo : data.start ≤ t) (hi : t < data.stop) : regular t := by
  change 11 ≤ t at lo
  change t < 59 at hi
  interval_cases t
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 11 0 = true) m)
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 12 0 = true) m)
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 13 0 = true) m)
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 14 0 = true) m)
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 15 0 = true) m)
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 16 0 = true) m)
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 17 0 = true) m)
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 18 0 = true) m)
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 19 0 = true) m)
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 20 0 = true) m)
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 21 0 = true) m)
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 22 0 = true) m)
  · intro l h m; change l ≤ 0 at h; have e : l = 0 := (by omega); subst l; exact False.elim ((by decide +kernel : ¬ data.marked 23 0 = true) m)
  · exact regular24
  · exact regular25
  · exact regular26
  · exact regular27
  · exact regular28
  · exact regular29
  · exact regular30
  · exact regular31
  · exact regular32
  · exact regular33
  · exact regular34
  · exact regular35
  · exact regular36
  · exact regular37
  · exact regular38
  · exact regular39
  · exact regular40
  · exact regular41
  · exact regular42
  · exact regular43
  · exact regular44
  · exact regular45
  · exact regular46
  · exact regular47
  · exact regular48
  · exact regular49
  · exact regular50
  · exact regular51
  · exact regular52
  · exact regular53
  · exact regular54
  · exact regular55
  · exact regular56
  · exact regular57
  · exact regular58
end TreeAudit.Fixed60

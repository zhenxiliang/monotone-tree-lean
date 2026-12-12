import TreeAudit.Range
import TreeAudit.TailLemmas

/-!
Alternative verification of all 80 Part D dimensions from five specific
types of large witnesses. The three smaller pair witnesses are isolated so
their kernel checks can be built independently. Some decompositions here
differ from the original search tables, with the same or a better upper bound.
-/
namespace TreeAudit.DList
open Tables Substitution TailLemmas Small Join Cutoffs

/-- Mathematical inputs, not assertions that external files were verified. -/
structure Inputs where
  t27 : Table 27 37
  c27 : t27.Cap 1
  t32 : Table 32 43
  c32 : t32.Cap 2
  p20 : HasPairs 27 2 18
  p23 : HasPairs 31 2 21
  p26 : HasPairs 35 2 24

/-- The 80 depths listed in D. -/
def Covered (d : ℕ) : Prop :=
  (1 ≤ d ∧ d ≤ 69) ∨ d ∈ ([71,72,74,75,77,78,81,82,84,85,88] : List ℕ)

set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

private theorem sufficient {d n m : ℕ} (tree : Embeds d m) (test : threshold d = n)
    (le : m ≤ n+1) : dimension d ≤ threshold d+1 := by
  rw [test]
  exact (dimension_le tree).trans le

theorem N27 : threshold 27 = 36 :=
  test 27 36 (by decide) (by decide +kernel) (by decide +kernel)
theorem N29 : threshold 29 = 39 :=
  test 29 39 (by decide) (by decide +kernel) (by decide +kernel)
theorem N30 : threshold 30 = 40 :=
  test 30 40 (by decide) (by decide +kernel) (by decide +kernel)
theorem N31 : threshold 31 = 42 :=
  test 31 42 (by decide) (by decide +kernel) (by decide +kernel)
theorem N32 : threshold 32 = 43 :=
  test 32 43 (by decide) (by decide +kernel) (by decide +kernel)
theorem N33 : threshold 33 = 44 :=
  test 33 44 (by decide) (by decide +kernel) (by decide +kernel)
theorem N34 : threshold 34 = 46 :=
  test 34 46 (by decide) (by decide +kernel) (by decide +kernel)
theorem N35 : threshold 35 = 47 :=
  test 35 47 (by decide) (by decide +kernel) (by decide +kernel)
theorem N36 : threshold 36 = 48 :=
  test 36 48 (by decide) (by decide +kernel) (by decide +kernel)
theorem N37 : threshold 37 = 50 :=
  test 37 50 (by decide) (by decide +kernel) (by decide +kernel)
theorem N38 : threshold 38 = 51 :=
  test 38 51 (by decide) (by decide +kernel) (by decide +kernel)
theorem N39 : threshold 39 = 52 :=
  test 39 52 (by decide) (by decide +kernel) (by decide +kernel)
theorem N40 : threshold 40 = 53 :=
  test 40 53 (by decide) (by decide +kernel) (by decide +kernel)
theorem N41 : threshold 41 = 55 :=
  test 41 55 (by decide) (by decide +kernel) (by decide +kernel)
theorem N42 : threshold 42 = 56 :=
  test 42 56 (by decide) (by decide +kernel) (by decide +kernel)
theorem N43 : threshold 43 = 57 :=
  test 43 57 (by decide) (by decide +kernel) (by decide +kernel)
theorem N44 : threshold 44 = 59 :=
  test 44 59 (by decide) (by decide +kernel) (by decide +kernel)
theorem N45 : threshold 45 = 60 :=
  test 45 60 (by decide) (by decide +kernel) (by decide +kernel)
theorem N46 : threshold 46 = 61 :=
  test 46 61 (by decide) (by decide +kernel) (by decide +kernel)
theorem N47 : threshold 47 = 63 :=
  test 47 63 (by decide) (by decide +kernel) (by decide +kernel)
theorem N48 : threshold 48 = 64 :=
  test 48 64 (by decide) (by decide +kernel) (by decide +kernel)
theorem N49 : threshold 49 = 65 :=
  test 49 65 (by decide) (by decide +kernel) (by decide +kernel)
theorem N50 : threshold 50 = 66 :=
  test 50 66 (by decide) (by decide +kernel) (by decide +kernel)
theorem N51 : threshold 51 = 68 :=
  test 51 68 (by decide) (by decide +kernel) (by decide +kernel)
theorem N52 : threshold 52 = 69 :=
  test 52 69 (by decide) (by decide +kernel) (by decide +kernel)
theorem N53 : threshold 53 = 70 :=
  test 53 70 (by decide) (by decide +kernel) (by decide +kernel)
theorem N54 : threshold 54 = 72 :=
  test 54 72 (by decide) (by decide +kernel) (by decide +kernel)
theorem N55 : threshold 55 = 73 :=
  test 55 73 (by decide) (by decide +kernel) (by decide +kernel)
theorem N56 : threshold 56 = 74 :=
  test 56 74 (by decide) (by decide +kernel) (by decide +kernel)
theorem N57 : threshold 57 = 76 :=
  test 57 76 (by decide) (by decide +kernel) (by decide +kernel)
theorem N58 : threshold 58 = 77 :=
  test 58 77 (by decide) (by decide +kernel) (by decide +kernel)
theorem N59 : threshold 59 = 78 :=
  test 59 78 (by decide) (by decide +kernel) (by decide +kernel)
theorem N60 : threshold 60 = 79 :=
  test 60 79 (by decide) (by decide +kernel) (by decide +kernel)
theorem N61 : threshold 61 = 81 :=
  test 61 81 (by decide) (by decide +kernel) (by decide +kernel)
theorem N62 : threshold 62 = 82 :=
  test 62 82 (by decide) (by decide +kernel) (by decide +kernel)
theorem N63 : threshold 63 = 83 :=
  test 63 83 (by decide) (by decide +kernel) (by decide +kernel)
theorem N64 : threshold 64 = 85 :=
  test 64 85 (by decide) (by decide +kernel) (by decide +kernel)
theorem N65 : threshold 65 = 86 :=
  test 65 86 (by decide) (by decide +kernel) (by decide +kernel)
theorem N66 : threshold 66 = 87 :=
  test 66 87 (by decide) (by decide +kernel) (by decide +kernel)
theorem N67 : threshold 67 = 89 :=
  test 67 89 (by decide) (by decide +kernel) (by decide +kernel)
theorem N68 : threshold 68 = 90 :=
  test 68 90 (by decide) (by decide +kernel) (by decide +kernel)
theorem N69 : threshold 69 = 91 :=
  test 69 91 (by decide) (by decide +kernel) (by decide +kernel)
theorem N71 : threshold 71 = 94 :=
  test 71 94 (by decide) (by decide +kernel) (by decide +kernel)
theorem N72 : threshold 72 = 95 :=
  test 72 95 (by decide) (by decide +kernel) (by decide +kernel)
theorem N74 : threshold 74 = 98 :=
  test 74 98 (by decide) (by decide +kernel) (by decide +kernel)
theorem N75 : threshold 75 = 99 :=
  test 75 99 (by decide) (by decide +kernel) (by decide +kernel)
theorem N77 : threshold 77 = 102 :=
  test 77 102 (by decide) (by decide +kernel) (by decide +kernel)
theorem N78 : threshold 78 = 103 :=
  test 78 103 (by decide) (by decide +kernel) (by decide +kernel)
theorem N81 : threshold 81 = 107 :=
  test 81 107 (by decide) (by decide +kernel) (by decide +kernel)
theorem N82 : threshold 82 = 108 :=
  test 82 108 (by decide) (by decide +kernel) (by decide +kernel)
theorem N84 : threshold 84 = 111 :=
  test 84 111 (by decide) (by decide +kernel) (by decide +kernel)
theorem N85 : threshold 85 = 112 :=
  test 85 112 (by decide) (by decide +kernel) (by decide +kernel)
theorem N88 : threshold 88 = 116 :=
  test 88 116 (by decide) (by decide +kernel) (by decide +kernel)

theorem from_pairs (P : Inputs) (h7 : HasPairs 10 2 5) (h10 : HasPairs 14 2 8)
    (h13 : HasPairs 18 2 11) {d : ℕ} (hd : Covered d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  have p20 : Embeds 20 27 := P.p20.embeds
  have p23 : Embeds 23 31 := P.p23.embeds
  have p26 : Embeds 26 35 := P.p26.embeds
  have p32 : Embeds 32 43 := ⟨P.t32.lab,P.t32.valid⟩
  refine ⟨lower_bound d,?_⟩
  rcases hd with ⟨lo,hi⟩ | he
  · by_cases sm : d ≤ 26
    · exact (through26 d lo sm).2
    have large : 27 ≤ d := Nat.lt_of_not_ge sm
    interval_cases d
    · exact sufficient (show Embeds 27 37 from ⟨P.t27.lab,P.t27.valid⟩) N27 (by decide)
    · exact sufficient (show Embeds 28 38 from injective_step (r:=1) P.t27 P.c27 (tree1)) N28 (by decide)
    · exact sufficient (show Embeds 29 39 from injective_step (r:=2) P.t27 P.c27 (tree2)) N29 (by decide)
    · exact sufficient (show Embeds 30 41 from injective_step (r:=4) P.t27 P.c27 (tree3)) N30 (by decide)
    · exact sufficient (show Embeds 31 42 from injective_step (r:=5) P.t27 P.c27 (tree4)) N31 (by decide)
    · exact sufficient (show Embeds 32 43 from p32) N32 (by decide)
    · exact sufficient (show Embeds 33 45 from injective_step (r:=8) P.t27 P.c27 (tree6)) N33 (by decide)
    · exact sufficient (show Embeds 34 46 from injective_step (r:=9) P.t27 P.c27 (tree7)) N34 (by decide)
    · exact sufficient (show Embeds 35 48 from injective_step (r:=11) P.t27 P.c27 (tree8)) N35 (by decide)
    · exact sufficient (show Embeds 36 49 from injective_step (r:=12) P.t27 P.c27 (tree9)) N36 (by decide)
    · exact sufficient (show Embeds 37 50 from injective_step (r:=13) P.t27 P.c27 (tree10)) N37 (by decide)
    · exact sufficient (show Embeds 38 52 from injective_step (r:=15) P.t27 P.c27 (tree11)) N38 (by decide)
    · exact sufficient (show Embeds 39 53 from injective_step (r:=16) P.t27 P.c27 (tree12)) N39 (by decide)
    · exact sufficient (show Embeds 40 54 from injective_step (r:=17) P.t27 P.c27 (tree13)) N40 (by decide)
    · exact sufficient (show Embeds 41 56 from injective_step (r:=19) P.t27 P.c27 (embeds_add (a:=1) (b:=13) (n:=2) (m:=18) (tree1) (tree13))) N41 (by decide)
    · exact sufficient (show Embeds 42 57 from injective_step (r:=20) P.t27 P.c27 (embeds_add (a:=2) (b:=13) (n:=3) (m:=18) (tree2) (tree13))) N42 (by decide)
    · exact sufficient (show Embeds 43 58 from embeds_add (a:=20) (b:=23) (n:=27) (m:=31) (p20) (p23)) N43 (by decide)
    · exact sufficient (show Embeds 44 60 from injective_step (r:=23) P.t27 P.c27 (embeds_add (a:=2) (b:=15) (n:=3) (m:=21) (tree2) (embeds_add (a:=2) (b:=13) (n:=3) (m:=18) (tree2) (tree13)))) N44 (by decide)
    · exact sufficient (show Embeds 45 61 from embeds_add (a:=2) (b:=43) (n:=3) (m:=58) (tree2) (embeds_add (a:=20) (b:=23) (n:=27) (m:=31) (p20) (p23))) N45 (by decide)
    · exact sufficient (show Embeds 46 62 from embeds_add (a:=20) (b:=26) (n:=27) (m:=35) (p20) (p26)) N46 (by decide)
    · exact sufficient (show Embeds 47 63 from injective_step (r:=26) P.t27 P.c27 (p20)) N47 (by decide)
    · exact sufficient (show Embeds 48 65 from injective_step (r:=28) P.t27 P.c27 (embeds_add (a:=1) (b:=20) (n:=2) (m:=27) (tree1) (p20))) N48 (by decide)
    · exact sufficient (show Embeds 49 66 from injective_step (r:=29) P.t27 P.c27 (embeds_add (a:=2) (b:=20) (n:=3) (m:=27) (tree2) (p20))) N49 (by decide)
    · exact sufficient (show Embeds 50 67 from injective_step (r:=30) P.t27 P.c27 (p23)) N50 (by decide)
    · exact sufficient (show Embeds 51 68 from pair_step (r:=25) P.t32 P.c32 (from_two P.p20)) N51 (by decide)
    · exact sufficient (show Embeds 52 70 from injective_step (r:=33) P.t27 P.c27 (embeds_add (a:=2) (b:=23) (n:=3) (m:=31) (tree2) (p23))) N52 (by decide)
    · exact sufficient (show Embeds 53 71 from injective_step (r:=34) P.t27 P.c27 (p26)) N53 (by decide)
    · exact sufficient (show Embeds 54 72 from pair_step (r:=29) P.t32 P.c32 (from_two P.p23)) N54 (by decide)
    · exact sufficient (show Embeds 55 74 from injective_step (r:=37) P.t27 P.c27 (injective_step (r:=1) P.t27 P.c27 (tree1))) N55 (by decide)
    · exact sufficient (show Embeds 56 75 from injective_step (r:=38) P.t27 P.c27 (injective_step (r:=2) P.t27 P.c27 (tree2))) N56 (by decide)
    · exact sufficient (show Embeds 57 76 from pair_step (r:=33) P.t32 P.c32 (from_two P.p26)) N57 (by decide)
    · exact sufficient (show Embeds 58 78 from injective_step (r:=41) P.t27 P.c27 (injective_step (r:=5) P.t27 P.c27 (tree4))) N58 (by decide)
    · exact sufficient (show Embeds 59 79 from injective_step (r:=42) P.t27 P.c27 (p32)) N59 (by decide)
    · exact sufficient (show Embeds 60 80 from shared_last P.t27 P.t32 P.c27 P.c32) N60 (by decide)
    · exact sufficient (show Embeds 61 82 from injective_step (r:=45) P.t27 P.c27 (injective_step (r:=9) P.t27 P.c27 (tree7))) N61 (by decide)
    · exact sufficient (show Embeds 62 83 from embeds_add (a:=2) (b:=60) (n:=3) (m:=80) (tree2) (shared_last P.t27 P.t32 P.c27 P.c32)) N62 (by decide)
    · exact sufficient (show Embeds 63 84 from pair_step (r:=41) P.t32 P.c32 (from_unit (h:=31) P.t32.toUnitTree)) N63 (by decide)
    · exact sufficient (show Embeds 64 86 from injective_step (r:=49) P.t27 P.c27 (injective_step (r:=13) P.t27 P.c27 (tree10))) N64 (by decide)
    · exact sufficient (show Embeds 65 87 from plain_one (r:=1) P.t32 P.t32 P.c32 P.c32 (tree1)) N65 (by decide)
    · exact sufficient (show Embeds 66 88 from plain_one (r:=2) P.t32 P.t32 P.c32 P.c32 (tree2)) N66 (by decide)
    · exact sufficient (show Embeds 67 90 from injective_step (r:=53) P.t27 P.c27 (injective_step (r:=17) P.t27 P.c27 (tree13))) N67 (by decide)
    · exact sufficient (show Embeds 68 91 from plain_one (r:=5) P.t32 P.t32 P.c32 P.c32 (tree4)) N68 (by decide)
    · exact sufficient (show Embeds 69 92 from both_pairs (r:=6) P.t32 P.t32 P.c32 P.c32 h7) N69 (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sufficient (show Embeds 71 95 from plain_one (r:=9) P.t32 P.t32 P.c32 P.c32 (tree7)) N71 (by decide)
  · exact sufficient (show Embeds 72 96 from both_pairs (r:=10) P.t32 P.t32 P.c32 P.c32 h10) N72 (by decide)
  · exact sufficient (show Embeds 74 99 from injective_step (r:=62) P.t27 P.c27 (injective_step (r:=26) P.t27 P.c27 (p20))) N74 (by decide)
  · exact sufficient (show Embeds 75 100 from both_pairs (r:=14) P.t32 P.t32 P.c32 P.c32 h13) N75 (by decide)
  · exact sufficient (show Embeds 77 103 from injective_step (r:=66) P.t27 P.c27 (injective_step (r:=30) P.t27 P.c27 (p23))) N77 (by decide)
  · exact sufficient (show Embeds 78 104 from injective_step (r:=67) P.t27 P.c27 (pair_step (r:=25) P.t32 P.c32 (from_two P.p20))) N78 (by decide)
  · exact sufficient (show Embeds 81 108 from injective_step (r:=71) P.t27 P.c27 (pair_step (r:=29) P.t32 P.c32 (from_two P.p23))) N81 (by decide)
  · exact sufficient (show Embeds 82 109 from both_pairs (r:=23) P.t32 P.t32 P.c32 P.c32 P.p20) N82 (by decide)
  · exact sufficient (show Embeds 84 112 from injective_step (r:=75) P.t27 P.c27 (pair_step (r:=33) P.t32 P.c32 (from_two P.p26))) N84 (by decide)
  · exact sufficient (show Embeds 85 113 from both_pairs (r:=27) P.t32 P.t32 P.c32 P.c32 P.p23) N85 (by decide)
  · exact sufficient (show Embeds 88 117 from both_pairs (r:=31) P.t32 P.t32 P.c32 P.c32 P.p26) N88 (by decide)

end TreeAudit.DList

import TreeAudit.DAssembly

/-!
Alternative Part D route. Six depths are reserved for a separate argument.
All 74 others use only three large input objects: the indicated extension
tables. The small paired templates 7,10,13 are verified by the kernel.
-/
namespace TreeAudit.DThree
open Tables Substitution TailLemmas Small Join Cutoffs DList PairedPacked

structure Inputs where
  t16 : Table 16 22
  c16 : t16.Cap 2
  t27 : Table 27 37
  c27 : t27.Cap 1
  t32 : Table 32 43
  c32 : t32.Cap 2

def Remaining (d : ℕ) : Prop := d ∈ ([78,81,82,84,85,88] : List ℕ)

set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

private theorem sufficient {d n m : ℕ} (tree : Embeds d m) (test : threshold d = n)
    (le : m ≤ n+1) : dimension d ≤ threshold d+1 := by
  rw [test]
  exact (dimension_le tree).trans le


theorem covered (P : Inputs) {d : ℕ} (hd : Covered d) (hnot : ¬Remaining d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  have p16 : Embeds 16 22 := ⟨P.t16.lab,P.t16.valid⟩
  have p27 : Embeds 27 37 := ⟨P.t27.lab,P.t27.valid⟩
  have p32 : Embeds 32 43 := ⟨P.t32.lab,P.t32.valid⟩

  refine ⟨lower_bound d,?_⟩
  rcases hd with ⟨lo,hi⟩ | he
  · by_cases sm : d ≤ 26
    · exact (through26 d lo sm).2
    have large : 27 ≤ d := Nat.lt_of_not_ge sm
    interval_cases d
    · exact sufficient (show Embeds 27 37 from p27) N27 (by decide)
    · exact sufficient (show Embeds 28 38 from injective_step (r:=1) P.t27 P.c27 (tree1)) N28 (by decide)
    · exact sufficient (show Embeds 29 39 from injective_step (r:=2) P.t27 P.c27 (tree2)) N29 (by decide)
    · exact sufficient (show Embeds 30 41 from injective_step (r:=4) P.t27 P.c27 (tree3)) N30 (by decide)
    · exact sufficient (show Embeds 31 42 from injective_step (r:=5) P.t27 P.c27 (tree4)) N31 (by decide)
    · exact sufficient (show Embeds 32 43 from p32) N32 (by decide)
    · exact sufficient (show Embeds 33 45 from plain_one (r:=1) P.t16 P.t16 P.c16 P.c16 tree1) N33 (by decide)
    · exact sufficient (show Embeds 34 46 from plain_one (r:=2) P.t16 P.t16 P.c16 P.c16 tree2) N34 (by decide)
    · exact sufficient (show Embeds 35 48 from plain_one (r:=4) P.t16 P.t16 P.c16 P.c16 tree3) N35 (by decide)
    · exact sufficient (show Embeds 36 49 from plain_one (r:=5) P.t16 P.t16 P.c16 P.c16 tree4) N36 (by decide)
    · exact sufficient (show Embeds 37 50 from both_pairs (r:=6) P.t16 P.t16 P.c16 P.c16 pair7) N37 (by decide)
    · exact sufficient (show Embeds 38 52 from plain_one (r:=8) P.t16 P.t16 P.c16 P.c16 tree6) N38 (by decide)
    · exact sufficient (show Embeds 39 53 from plain_one (r:=9) P.t16 P.t16 P.c16 P.c16 tree7) N39 (by decide)
    · exact sufficient (show Embeds 40 54 from both_pairs (r:=10) P.t16 P.t16 P.c16 P.c16 pair10) N40 (by decide)
    · exact sufficient (show Embeds 41 56 from plain_one (r:=12) P.t16 P.t16 P.c16 P.c16 tree9) N41 (by decide)
    · exact sufficient (show Embeds 42 57 from plain_one (r:=13) P.t16 P.t16 P.c16 P.c16 tree10) N42 (by decide)
    · exact sufficient (show Embeds 43 58 from both_pairs (r:=14) P.t16 P.t16 P.c16 P.c16 pair13) N43 (by decide)
    · exact sufficient (show Embeds 44 59 from shared_last P.t27 P.t16 P.c27 P.c16) N44 (by decide)
    · exact sufficient (show Embeds 45 61 from plain_one (r:=17) P.t16 P.t16 P.c16 P.c16 tree13) N45 (by decide)
    · exact sufficient (show Embeds 46 62 from embeds_add (a:=2) (b:=44) (n:=3) (m:=59) (tree2) (shared_last P.t27 P.t16 P.c27 P.c16)) N46 (by decide)
    · exact sufficient (show Embeds 47 63 from pair_step (r:=41) P.t16 P.c16 (from_unit (h:=31) P.t32.toUnitTree)) N47 (by decide)
    · exact sufficient (show Embeds 48 65 from embeds_add (a:=1) (b:=47) (n:=2) (m:=63) (tree1) (pair_step (r:=41) P.t16 P.c16 (from_unit (h:=31) P.t32.toUnitTree))) N48 (by decide)
    · exact sufficient (show Embeds 49 66 from plain_one (r:=1) P.t16 P.t32 P.c16 P.c32 tree1) N49 (by decide)
    · exact sufficient (show Embeds 50 67 from plain_one (r:=2) P.t16 P.t32 P.c16 P.c32 tree2) N50 (by decide)
    · exact sufficient (show Embeds 51 69 from plain_one (r:=4) P.t16 P.t32 P.c16 P.c32 tree3) N51 (by decide)
    · exact sufficient (show Embeds 52 70 from plain_one (r:=5) P.t16 P.t32 P.c16 P.c32 tree4) N52 (by decide)
    · exact sufficient (show Embeds 53 71 from both_pairs (r:=6) P.t16 P.t32 P.c16 P.c32 pair7) N53 (by decide)
    · exact sufficient (show Embeds 54 73 from plain_one (r:=8) P.t16 P.t32 P.c16 P.c32 tree6) N54 (by decide)
    · exact sufficient (show Embeds 55 74 from plain_one (r:=9) P.t16 P.t32 P.c16 P.c32 tree7) N55 (by decide)
    · exact sufficient (show Embeds 56 75 from both_pairs (r:=10) P.t16 P.t32 P.c16 P.c32 pair10) N56 (by decide)
    · exact sufficient (show Embeds 57 77 from plain_one (r:=12) P.t16 P.t32 P.c16 P.c32 tree9) N57 (by decide)
    · exact sufficient (show Embeds 58 78 from plain_one (r:=13) P.t16 P.t32 P.c16 P.c32 tree10) N58 (by decide)
    · exact sufficient (show Embeds 59 79 from both_pairs (r:=14) P.t16 P.t32 P.c16 P.c32 pair13) N59 (by decide)
    · exact sufficient (show Embeds 60 80 from shared_last P.t27 P.t32 P.c27 P.c32) N60 (by decide)
    · exact sufficient (show Embeds 61 82 from plain_one (r:=17) P.t16 P.t32 P.c16 P.c32 tree13) N61 (by decide)
    · exact sufficient (show Embeds 62 83 from embeds_add (a:=2) (b:=60) (n:=3) (m:=80) (tree2) (shared_last P.t27 P.t32 P.c27 P.c32)) N62 (by decide)
    · exact sufficient (show Embeds 63 84 from pair_step (r:=41) P.t32 P.c32 (from_unit (h:=31) P.t32.toUnitTree)) N63 (by decide)
    · exact sufficient (show Embeds 64 86 from injective_step (r:=49) P.t27 P.c27 (injective_step (r:=13) P.t27 P.c27 tree10)) N64 (by decide)
    · exact sufficient (show Embeds 65 87 from plain_one (r:=1) P.t32 P.t32 P.c32 P.c32 tree1) N65 (by decide)
    · exact sufficient (show Embeds 66 88 from plain_one (r:=2) P.t32 P.t32 P.c32 P.c32 tree2) N66 (by decide)
    · exact sufficient (show Embeds 67 90 from plain_one (r:=4) P.t32 P.t32 P.c32 P.c32 tree3) N67 (by decide)
    · exact sufficient (show Embeds 68 91 from plain_one (r:=5) P.t32 P.t32 P.c32 P.c32 tree4) N68 (by decide)
    · exact sufficient (show Embeds 69 92 from both_pairs (r:=6) P.t32 P.t32 P.c32 P.c32 pair7) N69 (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sufficient (show Embeds 71 95 from plain_one (r:=9) P.t32 P.t32 P.c32 P.c32 tree7) N71 (by decide)
  · exact sufficient (show Embeds 72 96 from both_pairs (r:=10) P.t32 P.t32 P.c32 P.c32 pair10) N72 (by decide)
  · exact sufficient (show Embeds 74 99 from plain_one (r:=13) P.t32 P.t32 P.c32 P.c32 tree10) N74 (by decide)
  · exact sufficient (show Embeds 75 100 from both_pairs (r:=14) P.t32 P.t32 P.c32 P.c32 pair13) N75 (by decide)
  · exact sufficient (show Embeds 77 103 from plain_one (r:=17) P.t32 P.t32 P.c32 P.c32 tree13) N77 (by decide)
  · exact False.elim (hnot (by unfold Remaining; decide))
  · exact False.elim (hnot (by unfold Remaining; decide))
  · exact False.elim (hnot (by unfold Remaining; decide))
  · exact False.elim (hnot (by unfold Remaining; decide))
  · exact False.elim (hnot (by unfold Remaining; decide))
  · exact False.elim (hnot (by unfold Remaining; decide))


theorem from_three (P : Inputs)
    (other : ∀ d, Remaining d → dimension d ≤ threshold d + 1)
    {d : ℕ} (hd : Covered d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  by_cases h : Remaining d
  · exact ⟨lower_bound _,other _ h⟩
  · exact covered P hd h

end TreeAudit.DThree

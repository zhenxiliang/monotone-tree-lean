import TreeAudit.T16Range

/-!
Exact reduction after overlap of the kernel-verified D depths and the
25 alternative A depths. No statement in this file imports external data
or asserts the correctness of the numerical computations.
-/

namespace TreeAudit.DResidual
open Tables Substitution TailLemmas Small DList PairedPacked

def Alternate (d : ℕ) : Prop := d ∈ ([51, 54, 55, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 74, 75, 77, 78, 81, 82, 84, 85, 88] : List ℕ)

def NewCoverage (d : ℕ) : Prop := d ∈ ([59, 65, 66, 68, 69, 71, 72, 74, 75, 78, 81, 82, 84, 85, 88] : List ℕ)

def Remaining (d : ℕ) : Prop := d ∈ ([50, 53, 56, 60, 63] : List ℕ)

theorem new_subset {d : ℕ} (h : NewCoverage d) : Alternate d := by
  simp only [NewCoverage,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Alternate <;> decide

theorem from_five_cases
    (extra : ∀ d, NewCoverage d → dimension d ≤ threshold d + 1)
    (hard : ∀ d, Remaining d → dimension d ≤ threshold d + 1)
    {d : ℕ} (hd : Covered d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  refine ⟨lower_bound d,?_⟩
  rcases hd with ⟨lo,hi⟩ | h
  · by_cases sm : d ≤ 49
    · exact (T16Range.through49 d lo sm).2
    have hl : 50 ≤ d := Nat.lt_of_not_ge sm
    interval_cases d
    · exact hard _ (by unfold Remaining; decide)
    · exact (T16Range.further 51 (by decide)).2
    · exact (T16Range.further 52 (by decide)).2
    · exact hard _ (by unfold Remaining; decide)
    · exact (T16Range.further 54 (by decide)).2
    · exact (T16Range.further 55 (by decide)).2
    · exact hard _ (by unfold Remaining; decide)
    · exact (T16Range.further 57 (by decide)).2
    · exact (T16Range.further 58 (by decide)).2
    · exact extra _ (by unfold NewCoverage; decide)
    · exact hard _ (by unfold Remaining; decide)
    · exact (T16Range.further 61 (by decide)).2
    · exact (T16Range.further 62 (by decide)).2
    · exact hard _ (by unfold Remaining; decide)
    · exact (T16Range.further 64 (by decide)).2
    · exact extra _ (by unfold NewCoverage; decide)
    · exact extra _ (by unfold NewCoverage; decide)
    · exact (T16Range.further 67 (by decide)).2
    · exact extra _ (by unfold NewCoverage; decide)
    · exact extra _ (by unfold NewCoverage; decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact extra _ (by unfold NewCoverage; decide)
  · exact extra _ (by unfold NewCoverage; decide)
  · exact extra _ (by unfold NewCoverage; decide)
  · exact extra _ (by unfold NewCoverage; decide)
  · exact (T16Range.further 77 (by decide)).2
  · exact extra _ (by unfold NewCoverage; decide)
  · exact extra _ (by unfold NewCoverage; decide)
  · exact extra _ (by unfold NewCoverage; decide)
  · exact extra _ (by unfold NewCoverage; decide)
  · exact extra _ (by unfold NewCoverage; decide)
  · exact extra _ (by unfold NewCoverage; decide)

/-- Four of the five residual cases from a single T32 table. -/
theorem from_T32 (S : Table 32 43) (hc : S.Cap 2)
    (extra : ∀ d, NewCoverage d → dimension d ≤ threshold d + 1)
    (at60 : dimension 60 ≤ threshold 60 + 1)
    {d : ℕ} (hd : Covered d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  refine from_five_cases extra ?_ hd
  intro k hk
  simp only [Remaining,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [N50]
    exact dimension_le (plain_one (r:=2) T16.table S T16.cap hc tree2)
  · rw [N53]
    exact dimension_le (both_pairs (r:=6) T16.table S T16.cap hc pair7)
  · rw [N56]
    exact dimension_le (both_pairs (r:=10) T16.table S T16.cap hc pair10)
  · exact at60
  · rw [N63]
    exact dimension_le (pair_step (r:=41) S hc (from_unit (h:=31) S.toUnitTree))

/-- T27 is needed only to discharge depth 60 via the shared final step. -/
theorem from_T27_T32 (T : Table 27 37) (S : Table 32 43) (ht : T.Cap 1) (hs : S.Cap 2)
    (extra : ∀ d, NewCoverage d → dimension d ≤ threshold d + 1)
    {d : ℕ} (hd : Covered d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  refine from_T32 S hs extra ?_ hd
  rw [N60]
  exact dimension_le (shared_last T S ht hs)

end TreeAudit.DResidual

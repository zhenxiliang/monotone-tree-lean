import TreeAudit.DResidual

/-!
Consequences of one 19/26 table with cap 2. The two shift recurrences
can be composed. This file is independent of any raw encoding of the table.
-/
namespace TreeAudit.T19Core

open Tables Small DList

variable (T : Table 19 26) (ht : T.Cap 2)
include ht

theorem shift {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (E : Embeds k m) :
    Embeds (k+18) (m+24) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1+a+18 = 19+a by omega,show 2+b+24 = 26+b by omega]
  exact RootPair.compress T ht E

theorem shift18 (d : ℕ) (hd : 1 ≤ d) :
    dimension (d+18) ≤ dimension d + 24 := by
  have hm : 2 ≤ dimension d := by
    by_cases h : d=1
    · rw [h,D1]
    · exact le_trans (show 2 ≤ d by omega) (leaf_bound (dimension_spec d)).1
  exact dimension_le (shift T ht hd hm (dimension_spec d))

theorem e20 : Embeds 20 27 := shift T ht (by decide) (by decide) tree2
theorem e35 : Embeds 35 47 := shift T ht (by decide) (by decide) T16Range.e17
theorem e38 : Embeds 38 51 := shift T ht (by decide) (by decide) (e20 T ht)
theorem e50 : Embeds 50 67 := shift T ht (by decide) (by decide) T16Range.e32
theorem e53 : Embeds 53 71 := shift T ht (by decide) (by decide) (e35 T ht)
theorem e56 : Embeds 56 75 := shift T ht (by decide) (by decide) (e38 T ht)
theorem e65 : Embeds 65 87 := shift T ht (by decide) (by decide) T16Range.e47
theorem e68 : Embeds 68 91 := shift T ht (by decide) (by decide) (e50 T ht)
theorem e71 : Embeds 71 95 := shift T ht (by decide) (by decide) (e53 T ht)
theorem e74 : Embeds 74 99 := shift T ht (by decide) (by decide) (e56 T ht)

theorem exact20 : dimension 20 = 27 :=
  Nat.le_antisymm (dimension_le (e20 T ht)) (N20 ▸ lower_bound 20)
theorem exact35 : dimension 35 = 47 :=
  Nat.le_antisymm (dimension_le (e35 T ht)) (N35 ▸ lower_bound 35)
theorem exact38 : dimension 38 = 51 :=
  Nat.le_antisymm (dimension_le (e38 T ht)) (N38 ▸ lower_bound 38)

theorem through58 (d : ℕ) (hd : 1 ≤ d) (hmax : d ≤ 58) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  by_cases h : d ≤ 49
  · exact T16Range.through49 d hd h
  have lo : 50 ≤ d := Nat.lt_of_not_ge h
  interval_cases d
  · exact ⟨lower_bound _,N50 ▸ dimension_le (e50 T ht)⟩
  · exact T16Range.further _ (by decide)
  · exact T16Range.further _ (by decide)
  · exact ⟨lower_bound _,N53 ▸ dimension_le (e53 T ht)⟩
  · exact T16Range.further _ (by decide)
  · exact T16Range.further _ (by decide)
  · exact ⟨lower_bound _,N56 ▸ dimension_le (e56 T ht)⟩
  · exact T16Range.further _ (by decide)
  · exact T16Range.further _ (by decide)

theorem further (d : ℕ) (hd : d ∈ ([61,62,64,65,67,68,71,74,77] : List ℕ)) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact T16Range.further _ (by decide)
  · exact T16Range.further _ (by decide)
  · exact T16Range.further _ (by decide)
  · exact ⟨lower_bound _,N65 ▸ dimension_le (e65 T ht)⟩
  · exact T16Range.further _ (by decide)
  · exact ⟨lower_bound _,N68 ▸ dimension_le (e68 T ht)⟩
  · exact ⟨lower_bound _,N71 ▸ dimension_le (e71 T ht)⟩
  · exact ⟨lower_bound _,N74 ▸ dimension_le (e74 T ht)⟩
  · exact T16Range.further _ (by decide)

/-- Precisely the extra A rows still needed after both shifts. -/
def Extra (d : ℕ) : Prop := d ∈ ([59,66,69,72,75,78,81,82,84,85,88] : List ℕ)

/-- All 80 Part D depths from the two remaining hard cases and the extra
eleven numerical certificates. -/
theorem from_two_cases
    (extra : ∀ d, Extra d → dimension d ≤ threshold d + 1)
    (h60 : dimension 60 ≤ threshold 60 + 1) (h63 : dimension 63 ≤ threshold 63 + 1)
    {d : ℕ} (hd : Covered d) : threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  apply DResidual.from_five_cases _ _ hd
  · intro k hk
    simp only [DResidual.NewCoverage,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact extra _ (by unfold Extra; decide) |
      exact (further T ht _ (by decide)).2
  · intro k hk
    simp only [DResidual.Remaining,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · exact (through58 T ht _ (by decide) (by decide)).2
    · exact (through58 T ht _ (by decide) (by decide)).2
    · exact (through58 T ht _ (by decide) (by decide)).2
    · exact h60
    · exact h63

end TreeAudit.T19Core

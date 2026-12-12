import TreeAudit.Coverage
import TreeAudit.Small
import TreeAudit.RootBound

/-! Equivalent versions of the conjecture, including depth zero, and
the necessity of the additive constant one. -/
namespace TreeAudit
open Finset

theorem zero_dimension : dimension 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using dimension_bound 0)

theorem zero_threshold : threshold 0 = 0 :=
  Nat.eq_zero_of_le_zero ((lower_bound 0).trans zero_dimension.le)

theorem sharp_fourteen : dimension 14 = threshold 14 + 1 := by
  rw [Small.exact14,RootBound.depth14_threshold]

namespace Original
theorem count_implies_size {d n : ℕ}
    (cap : 2^d ≤ ∑ k ∈ Icc d n, Nat.choose n k) : d ≤ n := by
  by_contra! lt
  rw [Icc_eq_empty_of_lt lt,sum_empty] at cap
  exact (not_le.mpr (by positivity : 0 < (2:ℕ)^d)) cap

theorem without_restrictions :
    OneExtra ↔ ∀ (d n : ℕ),
      2^d ≤ ∑ k ∈ Icc d n, Nat.choose n k → MonotoneEmbedding d (n+1) := by
  constructor
  · intro h d n cap
    apply Coverage.strings _ (count_implies_size cap) cap
    rcases Nat.eq_zero_or_pos d with rfl|pos
    · rw [zero_dimension]; omega
    · exact h d pos
  · intro h
    exact equivalent.mpr (fun d n _ _ cap => h d n cap)

/-- Minimality in the original string representation. -/
theorem least_dimension (d : ℕ) :
    IsLeast {n : ℕ | MonotoneEmbedding d n} (dimension d) :=
  ⟨from_labels (dimension_spec d),fun _ he => dimension_le (to_labels he)⟩

theorem least_threshold (d : ℕ) :
    IsLeast {n : ℕ | 2^d ≤ ∑ k ∈ Icc d n, Nat.choose n k} (threshold d) :=
  ⟨(threshold_spec d).2,fun _ hc => Asymptotic.threshold_min (count_implies_size hc) hc⟩

theorem no_slack_fails : ¬ MonotoneEmbedding 14 (threshold 14) := by
  intro h
  have bad := dimension_le (to_labels h)
  rw [sharp_fourteen] at bad
  omega
end Original

theorem sharp_iff :
    OneExtra ↔ IsLeast {c : ℕ | ∀ d : ℕ, dimension d ≤ threshold d + c} 1 := by
  constructor
  · intro h
    constructor
    · intro d
      rcases Nat.eq_zero_or_pos d with rfl|pos
      · rw [zero_dimension]; omega
      · exact h d pos
    · intro c hc
      have a := hc 14
      rw [sharp_fourteen] at a
      omega
  · exact fun h d _ => h.1 d

end TreeAudit

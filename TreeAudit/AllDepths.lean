import TreeAudit.FirstGroup
import TreeAudit.MiddleGroup
import TreeAudit.LastGroup
import TreeAudit.T19Range

/-!
# A sharp one-coordinate bound for the complete binary tree

The sole finite obligations in Exhaustion.sufficient are supplied here
by closed theorems. The bounds are also stated in terms of a single
injection on all vertices of the tree and the coordinate order on bits.
-/
namespace TreeAudit
open Finset

/-- The conjecture exactly as defined in Tree.lean. -/
theorem one_extra : OneExtra :=
  Exhaustion.sufficient
    (fun d hd h => (T19Range.through58 d hd (by omega)).2)
    Exhaustion.first_proved Exhaustion.middle_proved Exhaustion.last_proved

/-- The two-sided theorem, including the single vertex at depth zero. -/
theorem all_depths (d : ℕ) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  refine ⟨lower_bound d,?_⟩
  rcases Nat.eq_zero_or_pos d with rfl|pos
  · rw [zero_dimension]; omega
  · exact one_extra d pos

theorem alternatives (d : ℕ) :
    dimension d = threshold d ∨ dimension d = threshold d + 1 := by
  obtain ⟨lo,hi⟩ := all_depths d
  omega

theorem threshold_embedding (d : ℕ) : Embeds d (threshold d + 1) :=
  Original.extend (dimension_spec d) (all_depths d).2

/-- The least uniform additive slack in the counting bound is one. -/
theorem optimal_slack :
    IsLeast {c : ℕ | ∀ d : ℕ, dimension d ≤ threshold d + c} 1 :=
  sharp_iff.mp one_extra

theorem original_conjecture : Original.Conjecture :=
  Original.equivalent.mp one_extra

/-- The binomial count alone suffices if one more bit is available.
All words, including the empty word, belong to a common vertex type. -/
theorem binary_form (d n : ℕ) (cap : 2^d ≤ ∑ k ∈ Icc d n, Nat.choose n k) :
    ∃ f : Original.Vertex d → (Fin (n+1) → Bool), Function.Injective f ∧
      ∀ (i : ℕ) (hi : i < d) (x : Word (i+1)),
        (∀ k, f ⟨i,hi.le,parent x⟩ k = true → f ⟨i+1,hi,x⟩ k = true) ∧
        ∃ k, f ⟨i,hi.le,parent x⟩ k = false ∧ f ⟨i+1,hi,x⟩ k = true :=
  Original.without_restrictions.mp one_extra d n cap

theorem sharp_binary_form : IsLeast {c : ℕ | ∀ d n : ℕ,
    2^d ≤ ∑ k ∈ Icc d n, Nat.choose n k → Original.MonotoneEmbedding d (n+c)} 1 := by
  refine ⟨Original.without_restrictions.mp one_extra,?_⟩
  intro c hc
  by_contra! h
  have z : c = 0 := by omega
  subst c
  exact Original.no_slack_fails (hc 14 (threshold 14) (threshold_spec 14).2)

end TreeAudit

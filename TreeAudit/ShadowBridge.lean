import TreeAudit.Incidence
import Mathlib.Combinatorics.SetFamily.Shadow

/-!
A7. Complements change direct successors into the first lower shadow and
arbitrary strict successors into the disjoint union of all proper lower levels.
-/

namespace TreeAudit.ShadowBridge

open Finset FinsetFamily

variable {n t : ℕ} {U : Finset (Finset (Fin n))}

/-- The actual terminal neighborhood, including jumps of more than one step. -/
def strictUpper (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun B => A ⊂ B

theorem mem_strictUpper {A B : Finset (Fin n)} :
    B ∈ strictUpper A ↔ A ⊂ B := by
  simp [strictUpper]

theorem card_complement (U : Finset (Finset (Fin n))) : Uᶜˢ.card = U.card :=
  card_compls U

theorem complement_sized (layer : ∀ A ∈ U, A.card = t) :
    (Uᶜˢ : Set (Finset (Fin n))).Sized (n - t) := by
  have h : (U : Set (Finset (Fin n))).Sized t := fun A hA => layer A hA
  simpa only [Fintype.card_fin] using h.compls

theorem columns_eq_upShadow (U : Finset (Finset (Fin n))) :
    Incidence.columns U = ∂⁺ U := by
  ext B
  simp only [Incidence.columns, mem_biUnion, Incidence.upper, mem_image, mem_compl,
    mem_upShadow_iff]

theorem shadow_complement (U : Finset (Finset (Fin n))) :
    ∂ Uᶜˢ = (Incidence.columns U)ᶜˢ := by
  rw [shadow_compls, columns_eq_upShadow]

theorem card_shadow_complement (U : Finset (Finset (Fin n))) :
    (∂ Uᶜˢ).card = (Incidence.columns U).card := by
  rw [shadow_complement, card_compls]

/-- An element in the complemented terminal neighborhood is a proper subset of
a member of the complemented family. -/
theorem mem_terminal_compl {B : Finset (Fin n)} :
    B ∈ (U.biUnion strictUpper)ᶜˢ ↔ ∃ A ∈ Uᶜˢ, B ⊂ A := by
  rw [mem_compls, mem_biUnion]
  constructor
  · rintro ⟨A, hA, hB⟩
    refine ⟨Aᶜ, mem_compls.mpr (by simpa using hA), ?_⟩
    have h : Bᶜᶜ < Aᶜ := compl_lt_compl_iff_lt.mpr (mem_strictUpper.mp hB)
    simpa only [compl_compl] using h
  · rintro ⟨A, hA, hB⟩
    have h : Aᶜ < Bᶜ := compl_lt_compl_iff_lt.mpr hB
    exact ⟨Aᶜ, mem_compls.mp hA, mem_strictUpper.mpr h⟩

/-- The k-index is the size of the surviving subset, including k = 0. -/
theorem strictUpper_complement (layer : ∀ A ∈ U, A.card = t) :
    (U.biUnion strictUpper)ᶜˢ =
      (range (n-t)).biUnion (fun k => ∂^[n-t-k] Uᶜˢ) := by
  ext B
  rw [mem_terminal_compl, mem_biUnion]
  have sized := complement_sized layer
  constructor
  · rintro ⟨A, hA, hBA⟩
    have hsize : A.card = n - t := sized hA
    have lt : B.card < n-t := hsize ▸ card_lt_card hBA
    refine ⟨B.card, mem_range.mpr lt, mem_shadow_iterate_iff_exists_mem_card_add.mpr
      ⟨A, hA, hBA.1, ?_⟩⟩
    rw [hsize, Nat.add_sub_of_le lt.le]
  · rintro ⟨k, hk, hB⟩
    obtain ⟨A, hA, hba, hsize⟩ :=
      mem_shadow_iterate_iff_exists_mem_card_add.mp hB
    refine ⟨A, hA, Finset.ssubset_iff_subset_ne.mpr ⟨hba, ?_⟩⟩
    have hlt : B.card < A.card := by
      rw [hsize]
      exact Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt (mem_range.mp hk))
    exact fun h => hlt.ne (congrArg Finset.card h)

/-- Distinct k-indices give disjoint families, so the cardinality is exactly
the sum of the iterated shadow cardinalities; no multiplicities are counted. -/
theorem strictUpper_card (layer : ∀ A ∈ U, A.card = t) :
    (U.biUnion strictUpper).card =
      ∑ k ∈ range (n-t), (∂^[n-t-k] Uᶜˢ).card := by
  rw [← card_compls (U.biUnion strictUpper), strictUpper_complement layer]
  apply card_biUnion
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro B hBi hBj
  have eqSize (k : ℕ) (hk : k ∈ range (n-t)) (hB : B ∈ ∂^[n-t-k] Uᶜˢ) :
      B.card = k := by
    have hs : B.card = n-t-(n-t-k) :=
      ((complement_sized layer).shadow_iterate (k := n-t-k)) hB
    exact hs.trans (Nat.sub_sub_self (mem_range.mp hk).le)
  exact hij ((eqSize i hi hBi).symm.trans (eqSize j hj hBj))

end TreeAudit.ShadowBridge

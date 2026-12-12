import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.Hall.Finite

/-!
A8. Preserve the right vertices of a partial matching when completing the matching.
The proof uses a union of closed sets in place of a sequence of augmenting paths.
A left vertex may already be a labelled copy of a parent.
-/

namespace TreeAudit.Repair

universe u v w
variable {L : Type u} {R : Type v} {I : Type w}

/-- A partial assignment on a subset of left vertices can be retained on that
subset if all owners (under the full assignment) of its right vertices are in
the same subset. -/
private def Closed (full : L → R) (left : I → L) (old : I → R) (P : L → Prop) : Prop :=
  ∀ x, P x → ∃ a, left a = x ∧ ∀ y, full y = old a → P y

private def Active (full : L → R) (left : I → L) (old : I → R) (x : L) : Prop :=
  ∃ P, Closed full left old P ∧ P x

private theorem active_closed (full : L → R) (left : I → L) (old : I → R) :
    Closed full left old (Active full left old) := by
  intro x h
  obtain ⟨P, hP, hx⟩ := h
  obtain ⟨a, ha, deps⟩ := hP x hx
  exact ⟨a, ha, fun y hy => ⟨P, hP, deps y hy⟩⟩

private theorem activate {full : L → R} {left : I → L} {old : I → R} (a : I)
    (deps : ∀ y, full y = old a → Active full left old y) :
    Active full left old (left a) := by
  refine ⟨fun x => x = left a ∨ Active full left old x, ?_, Or.inl rfl⟩
  intro x hx
  rcases hx with h | h
  · exact ⟨a, h.symm, fun y hy => Or.inr (deps y hy)⟩
  · obtain ⟨b, hb, rest⟩ := active_closed full left old x h
    exact ⟨b, hb, fun y hy => Or.inr (rest y hy)⟩

/-- A8 repair. The old partial matching is indexed by I and the two endpoint
maps are injective. Starting with any full matching on L, one can find a full
matching whose image contains every old right endpoint. No attribution of the
old right endpoints to particular left endpoints is required. -/
theorem extend_preserving_range (allowed : L → R → Prop)
    (full : L → R) (hfull : Function.Injective full) (okFull : ∀ x, allowed x (full x))
    (left : I → L) (old : I → R) (hleft : Function.Injective left)
    (hold : Function.Injective old) (okOld : ∀ a, allowed (left a) (old a)) :
    ∃ g : L → R, Function.Injective g ∧ (∀ x, allowed x (g x)) ∧
      ∀ a, ∃ x, g x = old a := by
  let P := Active full left old
  have pick : ∀ x : L, ∃ y : R,
      (P x ∧ ∃ a, left a = x ∧ old a = y ∧ ∀ z, full z = old a → P z) ∨
      (¬P x ∧ full x = y) := by
    intro x
    by_cases hx : P x
    · obtain ⟨a, ha, deps⟩ := active_closed full left old x hx
      exact ⟨old a, Or.inl ⟨hx, a, ha, rfl, deps⟩⟩
    · exact ⟨full x, Or.inr ⟨hx, rfl⟩⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice pick
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x y hxy
    rcases hg x with ⟨_, a, ha, ea, da⟩ | ⟨nx, ex⟩ <;>
      rcases hg y with ⟨_, b, hb, eb, db⟩ | ⟨ny, ey⟩
    · have hab := hold (ea.trans (hxy.trans eb.symm))
      exact ha.symm.trans ((congrArg left hab).trans hb)
    · exact False.elim (ny (da y (ey.trans (hxy.symm.trans ea.symm))))
    · exact False.elim (nx (db x (ex.trans (hxy.trans eb.symm))))
    · exact hfull (ex.trans (hxy.trans ey.symm))
  · intro x
    rcases hg x with ⟨_, a, ha, ea, _⟩ | ⟨_, ex⟩
    · rw [← ea, ← ha]
      exact okOld a
    · rw [← ex]
      exact okFull x
  · intro a
    by_cases found : ∃ y, full y = old a ∧ ¬P y
    · obtain ⟨y, hy, ny⟩ := found
      rcases hg y with ⟨py, _⟩ | ⟨_, ey⟩
      · exact False.elim (ny py)
      · exact ⟨y, ey.symm.trans hy⟩
    · have hx : P (left a) := activate a (fun y hy =>
        Classical.byContradiction fun ny => found ⟨y, hy, ny⟩)
      rcases hg (left a) with ⟨_, b, hb, eb, _⟩ | ⟨nx, _⟩
      · exact ⟨left a, eb.symm.trans (congrArg old (hleft hb))⟩
      · exact False.elim (nx hx)

open Finset

section Finite

variable [Fintype L] [DecidableEq R]

/-- A7: the Hall inequalities for whole parents suffice on the doubled left side.
No finiteness assumption on R is needed beyond each listed neighborhood. -/
theorem hall_two (neigh : L → Finset R)
    (hall : ∀ S : Finset L, 2 * S.card ≤ (S.biUnion neigh).card) :
    ∃ f : L × Bool → R, Function.Injective f ∧ ∀ x, f x ∈ neigh x.1 := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun x : L × Bool => neigh x.1)).mp
  intro W
  let S := W.image Prod.fst
  have hW : W ⊆ S ×ˢ (univ : Finset Bool) := by
    intro x hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨x, hx, rfl⟩, mem_univ _⟩
  have hN : S.biUnion neigh ⊆ W.biUnion (fun x => neigh x.1) := by
    intro r hr
    obtain ⟨l, hl, hlr⟩ := mem_biUnion.mp hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
    exact mem_biUnion.mpr ⟨x, hx, hlr⟩
  calc
    W.card ≤ (S ×ˢ (univ : Finset Bool)).card := card_le_card hW
    _ = 2 * S.card := by rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm]
    _ ≤ (S.biUnion neigh).card := hall S
    _ ≤ _ := card_le_card hN

/-- A8 in the notation of the proof. Each parent has two copies. The old
assignment saturates exactly the good designated parents. If Hall holds for all
parents, at most 2*(e+(beta-1)) new right vertices are needed on repair. -/
theorem repair_bound [DecidableEq L] (neigh : L → Finset R)
    (hall : ∀ S : Finset L, 2 * S.card ≤ (S.biUnion neigh).card)
    (designated good : Finset L) (hsub : good ⊆ designated)
    (e beta : ℕ)
    (hextra : ((univ : Finset L) \ designated).card ≤ e)
    (hbad : (designated \ good).card < beta)
    (old : (↥good × Bool) → R) (hold : Function.Injective old)
    (legal : ∀ x, old x ∈ neigh x.1.val) :
    ∃ g : L × Bool → R, Function.Injective g ∧ (∀ x, g x ∈ neigh x.1) ∧
      univ.image old ⊆ univ.image g ∧
      (univ.image g \ univ.image old).card ≤ 2 * (e + (beta - 1)) := by
  obtain ⟨f, hf, ok⟩ := hall_two neigh hall
  let left : (↥good × Bool) → L × Bool := Prod.map Subtype.val id
  have hl : Function.Injective left := Subtype.coe_injective.prodMap Function.injective_id
  obtain ⟨g, hg, hlegal, hretain⟩ := extend_preserving_range
    (fun (x : L × Bool) r => r ∈ neigh x.1) f hf ok left old hl hold legal
  have hkeep : univ.image old ⊆ univ.image g := by
    intro r hr
    obtain ⟨a, _, rfl⟩ := mem_image.mp hr
    obtain ⟨x, hx⟩ := hretain a
    exact mem_image.mpr ⟨x, mem_univ _, hx⟩
  refine ⟨g, hg, hlegal, hkeep, ?_⟩
  have hleft : Fintype.card L - good.card ≤ e + (beta - 1) := by
    have hs := Nat.add_le_add hextra (Nat.le_sub_one_of_lt hbad)
    rw [card_sdiff (subset_univ designated), card_sdiff hsub,
      Nat.sub_add_sub_cancel (card_le_card (subset_univ designated)) (card_le_card hsub),
      card_univ] at hs
    exact hs
  rw [card_sdiff hkeep, card_image_of_injective _ hg, card_image_of_injective _ hold,
    card_univ, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_coe, ← Nat.mul_sub_right_distrib, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 hleft

end Finite

end TreeAudit.Repair

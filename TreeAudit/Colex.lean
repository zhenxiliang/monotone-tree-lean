import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-! Integer shadow bounds for A7. This file uses finite Kruskal–Katona only. -/
namespace TreeAudit.Colex
open Finset Finset.Colex
open scoped FinsetFamily
attribute [-instance] instDecidableEqFin

variable {n r x : ℕ} {U V : Finset (Finset (Fin n))}

/-- The first x points of Fin n. -/
def ground (hx : x ≤ n) : Finset (Fin n) :=
  (range x).attachFin fun _ hu => lt_of_lt_of_le (mem_range.mp hu) hx

theorem card_ground (hx : x ≤ n) : (ground hx).card = x := by
  rw [ground,card_attachFin,card_range]

theorem mem_ground (hx : x ≤ n) {i : Fin n} : i ∈ ground hx ↔ i.val < x := by
  rw [ground,mem_attachFin,mem_range]

/-- All r-subsets supported on the first x points form a colex segment. -/
theorem ground_segment (hx : x ≤ n) (r : ℕ) :
    IsInitSeg ((ground hx).powersetCard r) r := by
  refine ⟨Set.sized_powersetCard _ _, ?_⟩
  rintro A B hA ⟨hBA,hB⟩
  refine mem_powersetCard.mpr ⟨?_, hB⟩
  intro i hi
  apply (mem_ground hx).mpr
  have h : toColex (B.image Fin.val) < toColex (A.image Fin.val) :=
    (toColex_image_lt_toColex_image Fin.val_strictMono).mpr hBA
  apply forall_lt_mono h.le _ i.val (mem_image.mpr ⟨i,hi,rfl⟩)
  intro j hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  exact (mem_ground hx).mp ((mem_powersetCard.mp hA).1 ha)

/-- Truncate a finite segment by repeatedly deleting its largest member. -/
theorem truncate (hU : IsInitSeg U r) (hm : x ≤ U.card) :
    ∃ B ⊆ U, B.card = x ∧ IsInitSeg B r := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases hm.eq_or_lt with h|h
    · exact ⟨U, Finset.Subset.refl _, h.symm, hU⟩
    have hne : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨A,hA,hmax⟩ := exists_max_image U toColex hne
    have hseg : IsInitSeg (U.erase A) r := by
      refine ⟨?_, ?_⟩
      · intro s hs
        exact hU.1 (mem_of_mem_erase hs)
      · rintro s t hs ⟨hts,ht⟩
        have hs' := mem_of_mem_erase hs
        refine mem_erase.mpr ⟨?_,hU.2 hs' ⟨hts,ht⟩⟩
        rintro rfl
        exact (not_le_of_gt hts) (hmax s hs')
    have hc : x ≤ (U.erase A).card := by rw [card_erase_of_mem hA]; omega
    obtain ⟨B,hB,hsize,his⟩ := ih (U.erase A) (erase_ssubset hA) hseg hc
    exact ⟨B,hB.trans (erase_subset _ _),hsize,his⟩

/-- Compact U into an initial family of the same size supported on x points.
Its complete sequence of iterated shadows is dominated by the original one. -/
theorem compact (hU : (U : Set (Finset (Fin n))).Sized r)
    (hx : x ≤ n) (hcard : U.card ≤ x.choose r) :
    ∃ (B : Finset (Finset (Fin n))) (G : Finset (Fin n)),
      B.card = U.card ∧ G.card = x ∧ B ⊆ G.powersetCard r ∧ IsInitSeg B r ∧
      ∀ k : ℕ, (∂^[k] B).card ≤ (∂^[k] U).card := by
  have hm : U.card ≤ ((ground hx).powersetCard r).card := by
    rwa [card_powersetCard,card_ground]
  obtain ⟨B,hB,he,hi⟩ := truncate (ground_segment hx r) hm
  exact ⟨B,ground hx,he,card_ground hx,hB,hi,fun _ => iterated_kk hU he.le hi⟩

/-- Since two initial segments are nested, cardinal order gives inclusion. -/
theorem nested (hU : IsInitSeg U r) (hV : IsInitSeg V r) (hc : U.card ≤ V.card) :
    U ⊆ V := by
  rcases hU.total hV with h|h
  · exact h
  · rw [eq_of_subset_of_card_le h hc]

/-- If r ≥ 2, the union of the lower shadow is the union of the original
family. Here only the containment in the direction we need is used. -/
theorem support_of_shadow (hU : (U : Set (Finset (Fin n))).Sized r)
    (hr : 2 ≤ r) {G : Finset (Fin n)} (hsh : ∂ U ⊆ G.powersetCard (r-1)) :
    U ⊆ G.powersetCard r := by
  intro s hs
  have hsize : s.card = r := hU hs
  refine mem_powersetCard.mpr ⟨?_,hsize⟩
  intro i hi
  obtain ⟨a,ha,hne⟩ := exists_mem_ne (show 1 < s.card by omega) i
  have hmem : s.erase a ∈ ∂ U := mem_shadow_iff.mpr ⟨s,hs,a,ha,rfl⟩
  exact (mem_powersetCard.mp (hsh hmem)).1 (mem_erase.mpr ⟨hne.symm,hi⟩)

/-- A shadow with at most C(x,r-1) members supports at most C(x,r) r-sets.
The bound is valid including equality and does not require real binomials. -/
theorem inverse (hU : (U : Set (Finset (Fin n))).Sized r)
    (hr : 2 ≤ r) (hx : x ≤ n) (hcard : (∂ U).card ≤ x.choose (r-1)) :
    U.card ≤ x.choose r := by
  have hmax : U.card ≤ n.choose r := by
    simpa only [Fintype.card_fin] using Set.Sized.card_le hU
  obtain ⟨B,_,hsize,_,_,hi,_⟩ := compact hU (le_refl n) hmax
  have hsh : (∂ B).card ≤ ((ground hx).powersetCard (r-1)).card := by
    rw [card_powersetCard,card_ground]
    exact (kruskal_katona hU hsize.le hi).trans hcard
  have hsub := nested hi.shadow (ground_segment hx (r-1)) hsh
  have bound := card_le_card (support_of_shadow hi.1 hr hsub)
  rwa [hsize,card_powersetCard,card_ground] at bound

end TreeAudit.Colex

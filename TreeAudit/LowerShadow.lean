import TreeAudit.Colex

/-! Local shadow inequalities on a specified finite ground set. -/
open Finset
open scoped FinsetFamily

namespace TreeAudit.LowerShadow
attribute [-instance] instDecidableEqFin

variable {n r x k : ℕ} (B : Finset (Finset (Fin n))) (G : Finset (Fin n))

/-- Count pairs (a,s) with a in B and s a k-subset of a. -/
theorem incidence (hk : k ≤ r) (hG : G.card = x) (hB : B ⊆ G.powersetCard r) :
    B.card * r.choose k ≤ (∂^[r-k] B).card * (x-k).choose (r-k) := by
  classical
  let D := ∂^[r-k] B
  have down (a) (ha : a ∈ B) :
      r.choose k ≤ ∑ s ∈ D, if s ⊆ a then 1 else 0 := by
    rw [← card_filter]
    have hc : a.card = r := (mem_powersetCard.mp (hB ha)).2
    have hsub : a.powersetCard k ⊆ D.filter (· ⊆ a) := by
      intro s hs
      obtain ⟨hsa,hks⟩ := mem_powersetCard.mp hs
      exact mem_filter.mpr ⟨mem_shadow_iterate_iff_exists_sdiff.mpr
        ⟨a,ha,hsa,by rw [card_sdiff hsa,hc,hks]⟩,hsa⟩
    simpa only [card_powersetCard,hc] using card_le_card hsub
  have up (s) (hs : s ∈ D) :
      (∑ a ∈ B, if s ⊆ a then 1 else 0) ≤ (x-k).choose (r-k) := by
    rw [← card_filter]
    obtain ⟨a,ha,hsa,hd⟩ := mem_shadow_iterate_iff_exists_mem_card_add.mp hs
    obtain ⟨haG,hra⟩ := mem_powersetCard.mp (hB ha)
    have hsG : s ⊆ G := Subset.trans hsa haG
    have hks : s.card = k := by omega
    let E := (G \ s).powersetCard (r-k)
    have hsub : B.filter (s ⊆ ·) ⊆ E.image (fun u => u ∪ s) := by
      intro b hb
      obtain ⟨hbB,hsb⟩ := mem_filter.mp hb
      obtain ⟨hbG,hrb⟩ := mem_powersetCard.mp (hB hbB)
      refine mem_image.mpr ⟨b \ s,?_,sdiff_union_of_subset hsb⟩
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hbG (Subset.refl _),
        by rw [card_sdiff hsb,hrb,hks]⟩
    have hc : E.card = (x-k).choose (r-k) := by
      simp only [E,card_powersetCard,card_sdiff hsG,hG,hks]
    exact (card_le_card hsub).trans (card_image_le.trans hc.le)
  calc
    _ = ∑ _a ∈ B, r.choose k := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ ∑ a ∈ B, ∑ s ∈ D, if s ⊆ a then 1 else 0 := sum_le_sum down
    _ = ∑ s ∈ D, ∑ a ∈ B, if s ⊆ a then 1 else 0 := sum_comm
    _ ≤ ∑ _s ∈ D, (x-k).choose (r-k) := sum_le_sum up
    _ = _ := by rw [sum_const,nsmul_eq_mul, Nat.cast_id]

theorem direct (hr : 1 ≤ r) (_hrx : r ≤ x) (hG : G.card = x)
    (hB : B ⊆ G.powersetCard r) :
    r * B.card ≤ (x-r+1) * (∂ B).card := by
  have h := incidence B G (Nat.sub_le r 1) hG hB
  rw [Nat.choose_symm hr,Nat.choose_one_right,Nat.sub_sub_self hr,
    Nat.choose_one_right,show x-(r-1)=x-r+1 by omega,Function.iterate_one] at h
  rwa [mul_comm,mul_comm (x-r+1)]

theorem ratio (hk : k ≤ r) (hrx : r ≤ x) (hG : G.card = x)
    (hB : B ⊆ G.powersetCard r) :
    B.card * x.choose k ≤ (∂^[r-k] B).card * x.choose r := by
  have h := incidence B G hk hG hB
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (Nat.sub_le_sub_right hrx k))
  calc
    _ = B.card * (x.choose k * (x-k).choose (r-k)) := by rw [mul_assoc]
    _ = B.card * (x.choose r * r.choose k) := by rw [Nat.choose_mul hrx hk]
    _ = B.card * r.choose k * x.choose r := by ac_rfl
    _ ≤ (∂^[r-k] B).card * (x-k).choose (r-k) * x.choose r := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl


variable {g : ℕ} {U : Finset (Finset (Fin n))}

/-- A7, integer direct-shadow bound, by colex compression. -/
theorem direct_bound (hU : (U : Set (Finset (Fin n))).Sized g) (hg : 2 ≤ g)
    (hgx : g ≤ x) (hxn : x ≤ n) (hs : (∂ U).card ≤ x.choose (g-1)) :
    g * U.card ≤ (x-g+1) * (∂ U).card := by
  have hcard := TreeAudit.Colex.inverse hU hg hxn hs
  obtain ⟨V,T,hV,hT,hsub,_,hsh⟩ := TreeAudit.Colex.compact hU hxn hcard
  have h := direct V T (by omega) hgx hT hsub
  rw [hV] at h
  exact h.trans (Nat.mul_le_mul_left _ (by simpa only [Function.iterate_one] using hsh 1))

/-- A7, termwise estimate for all ranks at most g-1; apply compactness
    to the shadow itself, then compare its iterated shadows to those of U. -/
theorem rank_bound (hU : (U : Set (Finset (Fin n))).Sized g)
    (hgx : g ≤ x) (hxn : x ≤ n) (hs : (∂ U).card ≤ x.choose (g-1))
    (hk : k < g) :
    (∂ U).card * x.choose k ≤ (∂^[g-k] U).card * x.choose (g-1) := by
  obtain ⟨V,T,hV,hT,hsub,_,hsh⟩ := TreeAudit.Colex.compact hU.shadow hxn hs
  have h := ratio V T (show k ≤ g-1 by omega) (by omega) hT hsub
  rw [hV] at h
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [show g-k = (g-1-k).succ by omega, Function.iterate_succ_apply]
  exact hsh _

/-- Both integer shadow inequalities required for the forward Hall filters. -/
theorem main (hU : (U : Set (Finset (Fin n))).Sized g) (hg : 2 ≤ g)
    (hgx : g ≤ x) (hxn : x ≤ n) (hs : (∂ U).card ≤ x.choose (g-1)) :
    g * U.card ≤ (x-g+1) * (∂ U).card ∧
    (∂ U).card * (∑ k ∈ range g, x.choose k) ≤
      (∑ k ∈ range g, (∂^[g-k] U).card) * x.choose (g-1) := by
  refine ⟨direct_bound hU hg hgx hxn hs, ?_⟩
  rw [mul_sum,sum_mul]
  exact sum_le_sum (fun k hk => rank_bound hU hgx hxn hs (mem_range.mp hk))

end TreeAudit.LowerShadow

import TreeAudit.Forced
import TreeAudit.Tree

/-! Multistep coupling of two uniform conditional laws. -/
namespace TreeAudit.Tau
open Finset Swap
open scoped Classical
noncomputable section
variable {n : ℕ}

private def liftOutside (T S : Finset (Fin n)) (hd : ∀ a ∈ S, a ∉ T) :
    {z : {a // a ∉ T} // z.1 ∈ S} ≃ {a // a ∈ S} where
  toFun z := ⟨z.1.1,z.2⟩
  invFun z := ⟨⟨z.1,hd _ z.2⟩,z.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem outside_perm (T S R : Finset (Fin n)) (hs : ∀ a ∈ S, a ∉ T)
    (hr : ∀ a ∈ R, a ∉ T) (hcard : S.card = R.card) :
    ∃ e : Equiv.Perm (Fin n), (∀ a ∈ T, e a = a) ∧ S.image e = R := by
  let C := {a // a ∉ T}
  let f : {z:C // z.1 ∈ S} ≃ {z:C // z.1 ∈ R} :=
    ((liftOutside T S hs).trans (equivOfCardEq hcard)).trans (liftOutside T R hr).symm
  let g : Equiv.Perm C := Equiv.extendSubtype f
  let e : Equiv.Perm (Fin n) := g.extendDomain (p:=fun a => a ∉ T) (Equiv.refl C)
  refine ⟨e,fun a ha => ?_,?_⟩
  · exact g.extendDomain_apply_not_subtype (p:=fun a => a ∉ T)
      (Equiv.refl C) (by simpa using ha)
  · apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ e.injective,hcard])
    apply image_subset_iff.mpr
    intro a ha
    have h := Equiv.extendSubtype_mem f ⟨a,hs _ ha⟩ ha
    unfold e
    rw [g.extendDomain_apply_subtype (p:=fun z => z ∉ T) (Equiv.refl C) (b:=a) (hs _ ha)]
    exact h

variable {h e : ℕ} {A E B : Cube n} {X : Cube n → ℝ}

def mean (e : ℕ) (A : Cube n) (f : Cube n → ℝ) : ℝ :=
  (∑ U ∈ supersets e A, f U) / (supersets e A).card

theorem mean_same (A : Cube n) (f : Cube n → ℝ) : mean A.card A f = f A := by
  have eq : supersets A.card A = {A} := by
    ext U
    rw [mem_sup,mem_singleton]
    exact ⟨fun ⟨a,c⟩ => (eq_of_subset_of_card_le a c.le).symm,
      fun h => h.symm ▸ ⟨Subset.refl _, rfl⟩⟩
  simp [mean,eq]

theorem mean_step (f : Cube n → ℝ) (ha : A.card < e) (he : e < n) :
    ∑ x ∈ Aᶜ, mean e (insert x A) f = ((n-A.card:ℕ):ℝ)*mean e A f := by
  simpa only [Swap.cond,inv_inv,mean] using sum_cond (fun T => (f T)⁻¹) ha he

theorem tower (X : Cube n → ℝ) (ha : A.card ≤ e) (he : e ≤ h) (hh : h < n) :
    mean e A (fun B => Swap.cond h B X) = Swap.cond h A X := by
  generalize hs : A.card = i at ha
  induction ha using Nat.decreasingInduction generalizing A with
  | self =>
    rw [← hs,mean_same]
  | of_succ i hi ih =>
    have lt : A.card < e := by omega
    apply mul_left_cancel₀ (show ((n-A.card:ℕ):ℝ) ≠ 0 from
      (Nat.cast_pos.mpr (by omega) : (0:ℝ) < (n-A.card:ℕ)).ne')
    rw [← mean_step _ lt (he.trans_lt hh),← sum_cond X (lt.trans_le he) hh]
    exact sum_congr rfl fun x hx => ih (by rw [card_insert_of_not_mem (mem_compl.mp hx),hs])

theorem image_law (p : Equiv.Perm (Fin n)) (hp : E.image p = B) (h : ℕ)
    (f : Cube n → ℝ) :
    ∑ T ∈ supersets h E, f (T.image p) = ∑ U ∈ supersets h B, f U := by
  have inv (q : Equiv.Perm (Fin n)) (T : Cube n) : (T.image q).image q.symm = T := by
    rw [image_image,show (⇑q.symm ∘ ⇑q) = id by ext; simp,image_id]
  have rev : B.image p.symm = E := hp ▸ inv p E
  have send {S W : Cube n} {q : Equiv.Perm (Fin n)} (hq : S.image q = W)
      (U : Cube n) (hu : U ∈ supersets h S) : U.image q ∈ supersets h W := by
    obtain ⟨sub,size⟩ := mem_sup.mp hu
    rw [← hq]
    exact mem_sup.mpr ⟨Finset.image_mono q sub,(card_image_of_injective _ q.injective).trans size⟩
  exact sum_nbij' (fun U => U.image p) (fun U => U.image p.symm)
    (send hp) (send rev) (fun U _ => inv p U) (fun U _ => inv p.symm U) (by intros;rfl)

theorem couple (hp : ∀ T, 0 < X T) (hm : Monotone X) (eq : E.card = B.card)
    (he : E.card ≤ h) :
    mean h E (fun T => (X (T ∪ B))⁻¹) ≤ Swap.cond h B X := by
  obtain ⟨p,fix,pb⟩ := outside_perm (E ∪ B)ᶜ E B
    (fun x hx hno => mem_compl.mp hno (mem_union_left _ hx))
    (fun x hx hno => mem_compl.mp hno (mem_union_right _ hx)) eq
  have card : (supersets h E).card=(supersets h B).card := by
    rw [Forced.supersets_card he,Forced.supersets_card (eq ▸ he : B.card ≤ h),eq]
  unfold mean Swap.cond
  rw [card,← image_law p pb h (fun U => (X U)⁻¹)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum (fun T ht => (inv_le_inv₀ (hp _) (hp _)).mpr (hm ?_))
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  by_cases hxy : p x ∈ E ∪ B
  · rcases mem_union.mp hxy with hE|hB
    · exact mem_union_left _ ((mem_sup.mp ht).1 hE)
    · exact mem_union_right _ hB
  · have same := p.injective (fix (p x) (mem_compl.mpr hxy))
    exact mem_union_left _ (same.symm ▸ hx)

theorem coupling (hp : ∀ T, 0 < X T) (hm : Monotone X)
    (sub : A ⊆ E) (he : E.card ≤ h) (hh : h < n) :
    mean h E (fun T => mean E.card A (fun B => (X (T ∪ B))⁻¹)) ≤ Swap.cond h A X := by
  calc
    _ = mean E.card A (fun B => mean h E (fun T => (X (T ∪ B))⁻¹)) := by
      simp only [mean,div_eq_mul_inv,← sum_mul]
      rw [sum_comm,mul_right_comm]
    _ ≤ mean E.card A (fun B => Swap.cond h B X) :=
      div_le_div_of_nonneg_right (sum_le_sum fun B hb =>
        couple hp hm (mem_sup.mp hb).2.symm he) (Nat.cast_nonneg _)
    _ = _ := tower X (card_le_card sub) he hh

end
end TreeAudit.Tau

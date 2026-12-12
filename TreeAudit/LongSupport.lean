import TreeAudit.PowerInit
import TreeAudit.Route

/-! C2. One-step ratio from the number of physically used slots. -/
namespace TreeAudit.LongSupport
open TreeAudit.Bands TreeAudit.Endpoint TreeAudit.PathScale
open TreeAudit.Prefix TreeAudit.Swap TreeAudit.Assemble Finset
open scoped Classical
noncomputable section

variable {n d j B ell : ℕ} {q : Fin j → ℕ} {F : Family n}
variable {A T R : Cube n} {x : Fin n} {δ m : ℝ}

theorem support (e : Blocks q n) (a : Table q) :
    ∃ R : Cube n, R.card = ∑ i, 2^q i ∧ ∀ P ∈ family e a, P ⊆ R := by
  refine ⟨univ.image e,?_,?_⟩
  · rw [card_image_of_injective _ e.injective,card_univ,Fintype.card_sigma]
    exact sum_congr rfl fun i _ => slot_card q i
  · intro P hP
    obtain ⟨u,_,rfl⟩ := mem_image.mp hP
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact mem_image_of_mem e (mem_univ _)

theorem fixed (hF : ∀ P ∈ F, P ⊆ R) (hz : x ∉ R) :
    smoothed F ell δ m (insert x T) = smoothed F ell δ m T := by
  unfold smoothed
  congr 2
  refine sum_congr rfl fun P h => ?_
  have hn : x ∉ P \ T := fun ha => hz (hF P h (mem_sdiff.mp ha).1)
  rw [sdiff_insert,erase_eq_of_not_mem hn]

theorem outside (hF : ∀ P ∈ F, P ⊆ R) (ht : T.card = d)
    (hδ : 0 < δ) (hm : 0 < m) (x : Fin n) (ell : ℕ) :
    (((n-d:ℕ):ℝ)-R.card) * (smoothed F ell δ m T)⁻¹ ≤
      ∑ y ∈ Tᶜ, (smoothed F ell δ m (insert y (T.erase x)))⁻¹ := by
  have hs : ((n-d:ℕ):ℝ)-R.card ≤ ((Tᶜ \ R).card : ℝ) := by
    have h := card_sdiff_add_card_inter Tᶜ R
    have aux : (Tᶜ ∩ R).card ≤ R.card := card_le_card inter_subset_right
    have t : Tᶜ.card = n-d := by rw [card_compl,Fintype.card_fin,ht]
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show n-d ≤ (Tᶜ \ R).card+R.card by omega)
  have hp := smooth_pos F ell hδ hm
  calc
    _ ≤ ((Tᶜ \ R).card:ℝ) * (smoothed F ell δ m T)⁻¹ :=
      mul_le_mul_of_nonneg_right hs (inv_pos.mpr (hp T)).le
    _ = ∑ _y ∈ Tᶜ \ R, (smoothed F ell δ m T)⁻¹ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ Tᶜ \ R, (smoothed F ell δ m (insert y (T.erase x)))⁻¹ := by
      apply sum_le_sum
      intro y hy
      rw [fixed hF (mem_sdiff.mp hy).2]
      exact (inv_le_inv₀ (hp _) (hp _)).mpr (smooth_mono F ell δ hm (erase_subset _ _))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => (inv_pos.mpr (hp _)).le)

private theorem rearrange {p q a c M U V : ℝ} (hp : 0 < p) (ha : 0 < a) (hc : 0 < c)
    (hu : 0 ≤ U) (hm : M*147 ≤ 47*q) (hc0 : p*c=(p+q)*a) (hv : (q-M)*U ≤ p*V) :
    U/a ≤ H*((U+V)/c) := by
  rw [← mul_div_assoc,div_le_div_iff₀ ha hc]
  apply le_of_mul_le_mul_left _ hp
  unfold H
  have r : (p+q)*U ≤ (147:ℝ)/100*(p*(U+V)) := by
    linarith only [mul_le_mul_of_nonneg_right hm hu,hv,mul_nonneg hp.le hu]
  have z := mul_le_mul_of_nonneg_right r ha.le
  have x := congrArg (fun a => a*U) hc0
  dsimp only at x
  linarith only [z,x]

theorem step (hF : ∀ P ∈ F, P ⊆ R) (hr : (R.card:ℝ)*147 ≤ 47*((n-d:ℕ):ℝ))
    (ha : A.card < d) (hdn : d < n) (hx : x ∉ A)
    (hδ : 0 < δ) (hm : 0 < m) (ell : ℕ) :
    cond d (insert x A) (smoothed F ell δ m) / cond d A (smoothed F ell δ m) ≤ H := by
  let X := smoothed F ell δ m
  let p : ℝ := (d-A.card:ℕ)
  let q : ℝ := (n-d:ℕ)
  have hp : 0 < p := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ha)
  have hz := smooth_pos F ell hδ hm
  have hh : (insert x A).card ≤ d := by rw [card_insert_of_not_mem hx];omega
  have hpa := cond_pos hz ha.le hdn.le
  have hpi := cond_pos hz hh hdn.le
  have hc0 : 0 < ((supersets d A).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup ha.le hdn.le))
  have hc1 : 0 < ((supersets d (insert x A)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup hh hdn.le))
  have hc : p*((supersets d A).card:ℝ)=(p+q)*((supersets d (insert x A)).card:ℝ) := by
    have h := partition x d A (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    rw [h,mul_add,add_mul]
    exact congrArg (_ + ·) (swap_counts d hx).symm
  have hv : (q-R.card)*(∑ T ∈ supersets d (insert x A), (X T)⁻¹) ≤
      p * ∑ S ∈ without d A x, (X S)⁻¹ := by
    unfold p
    rw [← exchange d hx (fun T => (X T)⁻¹),mul_sum]
    exact sum_le_sum fun T hT => outside hF (mem_sup.mp hT).2 hδ hm x ell
  apply (div_le_iff₀ hpa).mpr
  unfold Swap.cond
  rw [partition x d A (fun T => (smoothed F ell δ m T)⁻¹)]
  exact rearrange hp hc1 hc0 (sum_nonneg (fun _ _ => (inv_pos.mpr (hz _)).le)) hr hc hv

end
end TreeAudit.LongSupport

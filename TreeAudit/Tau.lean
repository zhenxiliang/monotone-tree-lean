import TreeAudit.TauJensen
import TreeAudit.PrefixBridge

/-! The multistep estimate with the actual smoothed prefix weights.
No hypotheses on the shape of the prefix family are needed. -/
namespace TreeAudit.Tau
open Finset Swap Assemble
open scoped Classical
noncomputable section
variable {n h : ℕ} {A E : Cube n} (B : Family n) (L : ℕ) {δ M : ℝ}

def base (B : Family n) (δ M : ℝ) (E : Cube n) :=
  δ + M⁻¹ * ((B.filter fun P => P ⊆ E).card:ℝ)

def tau (B : Family n) (h L : ℕ) (δ M : ℝ) (E : Cube n) :=
  base B δ M E * PrefixBridge.H B h L δ M E

theorem base_pos (hd : 0 < δ) (hm : 0 < M) (E : Cube n) :
    0 < base B δ M E := by unfold base;positivity

theorem base_le (hm : 0 < M) {V : Cube n} (sub : E ⊆ V) :
    base B δ M E ≤ smoothed B L δ M V := by
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hm).le
  have eq : (∑ P ∈ B.filter (fun P => P ⊆ E), coeff L (P \ V).card) =
      ((B.filter (fun P => P ⊆ E)).card:ℝ) := by
    rw [sum_congr (g:=fun _ => (1:ℝ)) rfl (fun P hp => ?_)]
    · simp
    have s := Subset.trans (mem_filter.mp hp).2 sub
    simp [sdiff_eq_empty_iff_subset.mpr s,coeff]
  rw [← eq]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (coeff_pos _ _).le)

theorem increments (δ : ℝ) (hm : 0 < M) (E : Cube n) :
    Increments E (smoothed B L δ M) (base B δ M E) L := by
  intro V hv
  have point (P : Cube n) (_ : P ∈ B) :
      ∑ y ∈ Vᶜ, (coeff L (P \ insert y V).card - coeff L (P \ V).card) ≤
        (L:ℝ) * (coeff L (P \ V).card - if P ⊆ E then 1 else 0) := by
    by_cases sub : P ⊆ E
    · have s := sub.trans hv
      have si (y : Fin n) : P ⊆ insert y V := s.trans (subset_insert _ _)
      simp only [sdiff_eq_empty_iff_subset.mpr s,sdiff_eq_empty_iff_subset.mpr (si _),
        if_pos sub,sub_self,sum_const_zero]
      simp [coeff]
    · rw [if_neg sub,sub_zero]
      exact one_prefix L P V
  have bound := sum_le_sum point
  rw [← mul_sum,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at bound
  unfold smoothed base
  simp only [add_sub_add_left_eq_sub,← mul_sub,← sum_sub_distrib]
  rw [← mul_sum,sum_comm,mul_left_comm (L:ℝ)]
  exact mul_le_mul_of_nonneg_left bound (inv_pos.mpr hm).le

theorem compare (hd : 0 < δ) (hm : 0 < M) (sub : A ⊆ E) (he : E.card ≤ h) (hh : h < n) :
    PrefixBridge.H B h L δ M E / PrefixBridge.H B h L δ M A ≤
      1 + (factor n L A.card E.card - 1) * (1-tau B h L δ M E) :=
  comparison (increments B L δ hm E) (smooth_pos B L hd hm) (smooth_mono B L δ hm)
    (base_pos B hd hm E) (fun _ sub => base_le B L hm sub) sub he hh

theorem limits (hd : 0 < δ) (hm : 0 < M) (he : E.card ≤ h) (hh : h ≤ n) :
    δ * PrefixBridge.H B h L δ M E ≤ tau B h L δ M E ∧ tau B h L δ M E ≤ 1 := by
  have pos := cond_pos (smooth_pos B L hd hm) he hh
  have pay := smooth_pay B L hd hm he hh
  unfold tau base PrefixBridge.H
  constructor
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) pos.le
  · apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc,mul_add,← mul_assoc M M⁻¹,mul_inv_cancel₀ hm.ne',one_mul]
    linarith only [pay]

theorem charge (hm : 0 < M) (E : Cube n) :
    ((B.filter (fun P => P ⊆ E)).card:ℝ) * PrefixBridge.H B h L δ M E =
      M * (tau B h L δ M E - δ * PrefixBridge.H B h L δ M E) := by
  unfold tau base
  rw [add_mul,add_sub_cancel_left,← mul_assoc,← mul_assoc,mul_inv_cancel₀ hm.ne',one_mul]

end
end TreeAudit.Tau

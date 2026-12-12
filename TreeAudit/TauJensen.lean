import TreeAudit.TauGrowth
/-! A supporting line for w ↦ w/(R-(R-1)bw). The proof uses the
exact quadratic remainder and does not need a differentiability hypothesis. -/
namespace TreeAudit.Tau
open Finset Swap
noncomputable section
variable {n h L : ℕ} {A E : Cube n} {X : Cube n → ℝ} {R b : ℝ}

theorem tangent (hR : 1 ≤ R) (hb : 0 < b) {x : ℝ} (hx : b ≤ x) (u : ℝ) :
    R * x⁻¹ - (R-1)*b*u^2 ≤ (R-(R-1)*b*u)^2 * (b+R*(x-b))⁻¹ := by
  have hp := hb.trans_le hx
  have r0 := zero_le_one.trans hR
  have pos := add_pos_of_pos_of_nonneg hb (mul_nonneg r0 (sub_nonneg.mpr hx))
  rw [← div_eq_mul_inv,← div_eq_mul_inv,le_div_iff₀ pos]
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,sub_mul,div_mul_eq_mul_div,← mul_assoc R (b+R*(x-b)),
    mul_div_cancel_right₀ _ hp.ne']
  have nn := mul_nonneg (mul_nonneg (mul_nonneg r0 (sub_nonneg.mpr hR)) hb.le)
    (sq_nonneg (1-u*x))
  linarith only [nn]

theorem tangent_mean (hR : 1 ≤ R) (hb : 0 < b)
    (low : ∀ T, E ⊆ T → b ≤ X T) (he : E.card ≤ h) (hh : h ≤ n) :
    Swap.cond h E X ≤
      (R-(R-1)*b*Swap.cond h E X) * mean h E (fun T => (b+R*(X T-b))⁻¹) := by
  let u := Swap.cond h E X
  let a := R-(R-1)*b*u
  have hc : (0:ℝ) < (supersets h E).card :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup he hh))
  have small : b*u ≤ 1 := by
    unfold u Swap.cond
    rw [← mul_div_assoc,div_le_iff₀ hc,one_mul,mul_sum]
    apply le_trans _ (le_of_eq (show ∑ _T ∈ supersets h E, (1:ℝ) = _ by simp))
    refine sum_le_sum fun T ht => ?_
    have hx := low T (mem_sup.mp ht).1
    rw [← div_eq_mul_inv,div_le_iff₀ (hb.trans_le hx),one_mul]
    exact hx
  have pos : 0 < a := by
    unfold a
    linarith only [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr small)]
  have s := sum_le_sum (s:=supersets h E)
    (fun T ht => tangent hR hb (low T (mem_sup.mp ht).1) u)
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,← mul_sum] at s
  change u ≤ a * _
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc,← sq]
  calc
    a*u = (R*(∑ T ∈ supersets h E, (X T)⁻¹) -
        ((supersets h E).card:ℝ)*((R-1)*b*u^2)) / (supersets h E).card := by
      rw [sub_div,mul_div_assoc,mul_div_cancel_left₀ _ hc.ne']
      change a*u = R*u - (R-1)*b*u^2
      unfold a;ring
    _ ≤ _ := by
      unfold mean
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right s hc.le

theorem comparison (inc : Increments E X b L) (hp : ∀ V, 0 < X V)
    (hm : Monotone X) (hb : 0 < b) (low : ∀ V, E ⊆ V → b ≤ X V)
    (sub : A ⊆ E) (he : E.card ≤ h) (hh : h < n) :
    Swap.cond h E X / Swap.cond h A X ≤
      1+(factor n L A.card E.card-1)*(1-b*Swap.cond h E X) := by
  let r := factor n L A.card E.card
  have hr : 1 ≤ r := factor_one _ _ _ _
  have avg : mean h E (fun T => (b+r*(X T-b))⁻¹) ≤ Swap.cond h A X := by
    apply le_trans _ (coupling hp hm sub he hh)
    exact div_le_div_of_nonneg_right (sum_le_sum fun T ht =>
      inverse_growth inc hp hb low sub (he.trans_lt hh) (mem_sup.mp ht).1) (Nat.cast_nonneg _)
  have ha := cond_pos hp ((card_le_card sub).trans he) hh.le
  rw [div_le_iff₀ ha,show 1+(factor n L A.card E.card-1)*(1-b*Swap.cond h E X) =
      r-(r-1)*b*Swap.cond h E X by unfold r;ring]
  have th := tangent_mean hr hb low he hh.le
  have nz : 0 < mean h E (fun T => (b+r*(X T-b))⁻¹) := by
    have hn := nonempty_sup he hh.le
    refine div_pos (sum_pos (fun T ht => inv_pos.mpr ?_) hn) (Nat.cast_pos.mpr (card_pos.mpr hn))
    exact add_pos_of_pos_of_nonneg hb (mul_nonneg (zero_le_one.trans hr)
      (sub_nonneg.mpr (low T (mem_sup.mp ht).1)))
  exact th.trans (mul_le_mul_of_nonneg_left avg
    (nonneg_of_mul_nonneg_left ((cond_pos hp he hh.le).le.trans th) nz))

end
end TreeAudit.Tau

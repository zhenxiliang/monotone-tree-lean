import TreeAudit.PsiFixed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A14. Integral Taylor recurrence and joint budget. -/
open Finset hiding val
namespace TreeAudit.BudgetFixed
open TreeAudit.PsiFixed

/-- Process D terms after order k, forgetting the previously applied
    factor x^k/k!. For D=24, k=0 this is the descending loop on 24..1. -/
def horner (Q a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => Q
  | d+1,k => Q + horner Q a d (k+1) * a / (Q*(k+1))

def budget (Q a : ℕ) := up (Q*Q) (horner Q a 24 0)

noncomputable section

variable {Q a : ℕ}
theorem horner_pos (hQ : 0<Q) (a d k : ℕ) : 0 < horner Q a d k := by
  cases d with
  | zero => exact hQ
  | succ d => rw [horner]; exact lt_of_lt_of_le hQ (Nat.le_add_right _ _)

theorem down_real (p : ℕ) {q : ℕ} (hq : 0 < q) :
    ((p/q:ℕ):ℝ) ≤ (p:ℝ)/q := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hq)]
  exact_mod_cast Nat.div_mul_le_self p q

theorem horner_one (hQ : 0<Q) (a d k : ℕ) :
    val Q (horner Q a (d+1) k) ≤
      1 + val Q (horner Q a d (k+1)) * val Q a / ((k+1:ℕ):ℝ) := by
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hk : 0 < ((k+1:ℕ):ℝ) := by positivity
  unfold val
  rw [horner,Nat.cast_add,add_div,div_self hp.ne']
  apply add_le_add_left
  refine (div_le_div_of_nonneg_right (down_real _ (show 0 < Q*(k+1) by positivity)) hp.le).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

/-- A coefficient-by-coefficient lower bound, without using numerical logs. -/
theorem horner_aux (hQ : 0<Q) (a d k : ℕ) :
    ((val Q a)^k / k.factorial) * val Q (horner Q a d k) ≤
      ∑ i ∈ range (d+1), (val Q a)^(k+i)/(k+i).factorial := by
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  induction d generalizing k with
  | zero =>
    simp [horner,val,div_self hp.ne']
  | succ d ih =>
    have ha := val_nn Q a
    apply (mul_le_mul_of_nonneg_left (horner_one hQ a d k) (by positivity :
      0 ≤ val Q a ^ k / (k.factorial:ℝ))).trans
    rw [sum_range_succ',mul_add,mul_one,Nat.add_zero, add_comm]
    apply add_le_add_right
    have heq : val Q a^k / k.factorial *
        (val Q (horner Q a d (k+1)) * val Q a / ((k+1:ℕ):ℝ)) =
        val Q a^(k+1) / (k+1).factorial * val Q (horner Q a d (k+1)) := by
      rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
      ring
    rw [heq]
    apply (ih (k+1)).trans
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    rw [show k+1+i=k+(i+1) by omega]

theorem horner_lower (hQ : 0<Q) (a d : ℕ) :
    val Q (horner Q a d 0) ≤ Real.exp (val Q a) := by
  have h := horner_aux hQ a d 0
  simpa using h.trans (by simpa using Real.sum_le_exp_of_nonneg (val_nn Q a) (d+1))

theorem budget_bound (hQ : 0<Q) {x : ℝ} (ha : val Q a ≤ x) :
    Real.exp (-x) ≤ val Q (budget Q a) := by
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hh := horner_pos hQ a 24 0
  have hv : 0 < val Q (horner Q a 24 0) := div_pos (Nat.cast_pos.mpr hh) hp
  rw [Real.exp_neg]
  apply ((inv_le_inv₀ (Real.exp_pos _) hv).mpr
    ((horner_lower hQ a 24).trans (Real.exp_le_exp.mpr ha))).trans
  refine le_trans ?_ (val_up hQ (Q*Q) hh)
  unfold val
  rw [Nat.cast_mul,inv_div]
  exact le_of_eq (by field_simp;ring)

theorem budget_log (hQ : 0<Q) {R D M : ℝ} (hd : 0<D) (hm : 0<M)
    (ha : val Q a ≤ Real.log D - Real.log M - R) :
    M*Real.exp R/D ≤ val Q (budget Q a) := by
  apply le_trans _ (budget_bound hQ ha)
  rw [show -(Real.log D - Real.log M - R) = Real.log M + R - Real.log D by ring,
    Real.exp_sub,Real.exp_add,Real.exp_log hm,Real.exp_log hd]

theorem joint {ι : Type*} (hQ : 0<Q) (s : Finset ι)
    (a : ι → ℕ) (R D M : ι → ℝ)
    (hd : ∀ i ∈ s, 0<D i) (hm : ∀ i ∈ s, 0<M i)
    (ha : ∀ i ∈ s, val Q (a i) ≤ Real.log (D i) - Real.log (M i) - R i)
    (ht : ∑ i ∈ s, budget Q (a i) < Q) :
    ∑ i ∈ s, M i * Real.exp (R i) / D i < 1 := by
  apply lt_of_le_of_lt (sum_le_sum (fun i hi => budget_log hQ (hd i hi) (hm i hi) (ha i hi)))
  simp only [val,div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_lt_one (Nat.cast_pos.mpr hQ), ← Nat.cast_sum]
  exact_mod_cast ht

end
end TreeAudit.BudgetFixed

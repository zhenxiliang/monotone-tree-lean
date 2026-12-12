import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Endpoint-dependent group coefficients and the tilted potential estimate
used in the optional depth-60 argument, moment-note.md §§1,3.
-/
namespace TreeAudit.Moment
open Finset
noncomputable section

def rise (a b : ℝ) : ℝ := (Real.exp (a*b) - 1) / b

theorem rise_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ rise a b :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ha hb.le))) hb.le

/-- Chord from 0 to b. Only positive b is used. -/
theorem chord {a b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hxb : x ≤ b) :
    Real.exp (a*x) ≤ 1 + x * rise a b := by
  have h := convexOn_exp.2 (Set.mem_univ (a*b)) (Set.mem_univ (0 : ℝ))
    (div_nonneg hx hb.le) (sub_nonneg.mpr ((div_le_one hb).mpr hxb))
    (show x/b + (1-x/b) = 1 by ring)
  simp only [smul_eq_mul, Real.exp_zero, mul_zero, add_zero] at h
  have he : x/b * (a*b) = a*x := by field_simp; ring
  rw [he] at h
  refine h.trans_eq ?_
  unfold rise
  ring

/-- Each contributing endpoint may have its own upper cap, provided its
coefficient uses the same theta as the divisor. -/
theorem witness {ι : Type*} (s : Finset ι) (F c : ι → ℝ) {θ B : ℝ}
    (hθ : 0 ≤ θ) (hc : ∀ i ∈ s, 0 < c i)
    (bounds : ∀ i ∈ s, 0 ≤ F i ∧ F i ≤ c i) (hit : B ≤ ∑ i ∈ s, F i) :
    Real.exp (θ*B) ≤ ∏ i ∈ s, (1 + F i * rise θ (c i)) := by
  apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hit hθ)).trans
  rw [mul_sum,Real.exp_sum]
  exact prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun i hi => chord (hc i hi) (bounds i hi).1 (bounds i hi).2)

/-- The exponential endpoint contribution is majorized by W*f times
a bin-dependent coefficient. This is also valid when W = 0. -/
theorem endpoint {a W H P F f Hmax J : ℝ}
    (ha : 0 ≤ a) (hw : 0 ≤ W) (hH : 0 ≤ H)
    (hP : 0 < P) (hcap : W*H ≤ P)
    (hh : H ≤ Hmax) (hf : 0 < f) (hF : f ≤ F)
    (hJ : Hmax * rise a P / f ≤ J) :
    Real.exp (a*(W*H)) - 1 ≤ W * F * J := by
  have hr := rise_nonneg ha hP
  have hj0 : 0 ≤ J :=
    (div_nonneg (mul_nonneg (hH.trans hh) hr) hf.le).trans hJ
  have h := chord (a:=a) hP (mul_nonneg hw hH) hcap
  have hmul : H * rise a P ≤ F*J :=
    (mul_le_mul_of_nonneg_right hh hr).trans
      (((div_le_iff₀ hf).mp hJ).trans (by
        rw [mul_comm J]
        exact mul_le_mul_of_nonneg_right hF hj0))
  rw [mul_assoc W]
  refine (sub_le_iff_le_add'.mpr h).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hmul hw

/-- The weight chosen for d=60. -/
def tilt (D y : ℝ) : ℝ := (1+4*y/D)/5

theorem tilt_nonneg {D y : ℝ} (hD : 0 < D) (hy : 0 ≤ y) : 0 < tilt D y := by
  unfold tilt
  positivity

theorem tilt_sum {ι : Type*} (s : Finset ι) (W Y : ι → ℝ) {D : ℝ}
    (hD : 0 < D)
    (hmix : (∑ i ∈ s, W i * Y i) ≤ (∑ i ∈ s, W i) * D) :
    (∑ i ∈ s, W i * tilt D (Y i)) ≤ ∑ i ∈ s, W i := by
  have h : (∑ i ∈ s, W i * Y i) / D ≤ ∑ i ∈ s, W i :=
    (div_le_iff₀ hD).mpr hmix
  calc
    _ = (∑ i ∈ s, W i) / 5 + (4/5)*((∑ i ∈ s, W i * Y i) / D) := by
      simp only [div_eq_mul_inv,mul_sum,sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold tilt
      ring
    _ ≤ _ := by linarith only [h]

end
end TreeAudit.Moment

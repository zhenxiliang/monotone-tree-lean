import TreeAudit.MomentVariable
/-! Terminal numeric test at δ = 83/100. P bounds the weighted endpoint
count and b bounds its exponential secant. A zero P omits the secant. -/
namespace TreeAudit.MomentCheck
open Finset hiding val
open PlanFixed PsiFixed FeeFixed TauCalc
variable {Q K A D J y b r den : ℕ}

def densityOK (Q den r D J b : ℕ) := decide
  (50000*r*r*D*b ≤ J*den*83*(100*r*D + 332*(den-r)*Q))

def payment (Q den r D J K A y b : ℕ) : Bool :=
  if y=0 then true else
    decide (0<r ∧ r ≤ den) && densityOK Q den r D J b &&
      RiseFixed.test Q (scaledMul Q K A) y b

noncomputable section
theorem density (hQ : 0<Q) (hr : 0<r) (hd : r ≤ den)
    (hD : 0 < val Q D) (ok : densityOK Q den r D J b=true) :
    ((r:ℝ)/den/(83/100)) * val Q b /
      Moment.tilt (val Q D) (83/100*(1/((r:ℝ)/den)-1)) ≤ val Q J := by
  have pq : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
  have pr : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have pd : (0:ℝ) < den := Nat.cast_pos.mpr (hr.trans_le hd)
  have dx : (0:ℝ) < D := by
    by_contra! z
    exact not_le.mpr hD (div_nonpos_of_nonpos_of_nonneg z pq.le)
  have t : (50000:ℝ)*r*r*D*b ≤
      (J:ℝ)*den*83*(100*r*D + 332*((den-r:ℕ):ℝ)*Q) := by
    exact_mod_cast (of_decide_eq_true ok :
      50000*r*r*D*b ≤ J*den*83*(100*r*D + 332*(den-r)*Q))
  have pos : 0 < 100*(r:ℝ)*D + 332*((den-r:ℕ):ℝ)*Q := by positivity
  have eq : Moment.tilt (val Q D) (83/100*(1/((r:ℝ)/den)-1)) =
      (100*(r:ℝ)*D + 332*((den-r:ℕ):ℝ)*Q)/(500*r*D) := by
    rw [Nat.cast_sub hd]
    unfold Moment.tilt val
    field_simp
    ring
  rw [eq,div_div_eq_mul_div,div_le_iff₀ pos]
  unfold val
  field_simp
  rw [Nat.cast_sub hd] at t
  rw [div_le_div_iff₀ (by positivity) pq]
  linarith only [mul_le_mul_of_nonneg_right t pq.le]

theorem charge (hQ : 0<Q) (hD : 0 < val Q D)
    (ok : payment Q den r D J K A y b = true)
    (hy : 0 < val Q y) :
    0 < (r:ℝ)/den ∧ (r:ℝ)/den ≤ 1 ∧
    ((r:ℝ)/den/(83/100)) * Moment.rise (val Q K * val Q A) (val Q y) /
      Moment.tilt (val Q D) (83/100*(1/((r:ℝ)/den)-1)) ≤ val Q J := by
  have ny : y ≠ 0 := by intro hz; simp [val,hz] at hy
  rw [payment,if_neg ny] at ok
  obtain ⟨pair,last⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨size,money⟩ := Bool.and_eq_true _ _ |>.mp pair
  obtain ⟨hr,hd⟩ := of_decide_eq_true size
  have pd : (0:ℝ) < den := Nat.cast_pos.mpr (hr.trans_le hd)
  have pr : 0 < (r:ℝ)/den := by positivity
  have cap : (r:ℝ)/den ≤ 1 := (div_le_one pd).mpr (Nat.cast_le.mpr hd)
  refine ⟨pr,cap,le_trans ?_ (density hQ hr hd hD money)⟩
  have nn := Moment.tilt_nonneg hD (mul_nonneg (by norm_num : (0:ℝ) ≤ 83/100)
    (sub_nonneg.mpr ((one_le_div pr).mpr cap)))
  have e := (RiseFixed.rise_mono (scaledMul_bound hQ K A) hy le_rfl).trans
    (RiseFixed.rise_test hQ last)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (by positivity)) nn.le

theorem end_cost {u c : ℕ} (hQ : 0 < Q)
    (h : Q * RiseFixed.ceilLog Q u c ≤ K*A) :
    1 + val Q u * val Q c ≤ Real.exp (val Q K * val Q A) := by
  have hp := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (val_nn Q u) (val_nn Q c))
  apply (Real.log_le_iff_le_exp hp).mp
  refine (RiseFixed.ceil_bound hQ u c).trans ?_
  have hq : (0:ℝ)<Q := Nat.cast_pos.mpr hQ
  have e : (Q:ℝ)*RiseFixed.ceilLog Q u c ≤ (K:ℝ)*A := by exact_mod_cast h
  unfold val
  rw [div_mul_div_comm,← div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hq).mpr (by rwa [mul_comm _ (Q:ℝ)])) hq.le
end
end TreeAudit.MomentCheck

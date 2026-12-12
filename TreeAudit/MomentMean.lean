import TreeAudit.MomentNeighbors
import TreeAudit.TauMesh

/-!
First and mixed moments on the actual last layer. The input bound
is the conditional mean from the selected prefix, with no independence
assumption on its rows.
-/
namespace TreeAudit.Moment
open Finset Route Assemble Swap
open scoped Classical
noncomputable section

variable {n j h L : ℕ} {M δ bound h₀ D μ : ℝ} {B : Family n}

/-- The normalized number of prefix labels contained in the endpoint. -/
def rawW (B : Family n) (M : ℝ) (E : Cube n) :=
  M⁻¹ * ((B.filter fun X => X ⊆ E).card : ℝ)

/-- The smoothed count before adding the positive offset. -/
def weighted (B : Family n) (L : ℕ) (M : ℝ) (E : Cube n) :=
  smoothed B L 0 M E

theorem rawW_nonneg (B : Family n) (hm : 0 < M) (E : Cube n) :
    0 ≤ rawW B M E := by unfold rawW; positivity

theorem weighted_nonneg (B : Family n) (L : ℕ) (hm : 0 < M) (E : Cube n) :
    0 ≤ weighted B L M E := by
  rw [weighted,smoothed,zero_add]
  exact mul_nonneg (inv_pos.mpr hm).le (sum_nonneg (fun _ _ => (coeff_pos _ _).le))

theorem weighted_add (B : Family n) (L : ℕ) (δ M : ℝ) (E : Cube n) :
    δ + weighted B L M E = smoothed B L δ M E := by simp [weighted,smoothed]

theorem rawW_mul (B : Family n) (M : ℝ) (h : ℕ) (f : Cube n → ℝ) :
    ∑ E ∈ level n h, rawW B M E * f E =
      M⁻¹ * (∑ X ∈ B, ∑ E ∈ supersets h X, f E) := by
  have slice (X : Cube n) : (level n h).filter (fun E => X ⊆ E) = supersets h X := by
    ext E
    simp only [mem_filter,mem_level,mem_sup,and_comm]
  simp only [rawW,mul_assoc,←mul_sum]
  congr 1
  simp_rw [←slice,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro E _
  rw [←sum_filter,sum_const,nsmul_eq_mul]

theorem rawW_sum (good : Prefix.Good n j h L δ M bound B h₀) (hj : j ≤ h) :
    ∑ E ∈ level n h, rawW B M E = (2:ℝ)^j / M * (n-j).choose (h-j) := by
  have e := rawW_mul B M h (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at e
  have eq (X) (hx : X ∈ B) : ((supersets h X).card:ℝ) = ((n-j).choose (h-j):ℝ) := by
    have hh := (realized_info good.realized).1 X hx
    rw [Forced.supersets_card (hh.trans_le hj),hh]
  rw [e,sum_congr rfl eq,sum_const,nsmul_eq_mul,(realized_info good.realized).2]
  push_cast
  ring

/-- Equation (5) of moment-note.md. -/
theorem mixed (good : Prefix.Good n j h L δ M bound B h₀)
    (hj : j ≤ h) (hn : h ≤ n) (hm : 0 < M) (hD : bound/M ≤ D) :
    (∑ E ∈ level n h, rawW B M E * weighted B L M E) ≤
      (∑ E ∈ level n h, rawW B M E) * D := by
  rw [rawW_mul,sum_mul,rawW_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hm).le
  apply sum_le_sum
  intro X hx
  rw [sum_const,nsmul_eq_mul]
  unfold weighted
  rw [Prefix.sum_smoothed B L 0 M (((realized_info good.realized).1 X hx).trans_le hj) hn,
      zero_add]
  exact mul_le_mul_of_nonneg_left ((good.initial X hx).trans hD) (Nat.cast_nonneg _)

theorem terminal (good : Prefix.Good n j h L δ M bound B h₀)
    (hj : j ≤ h) (hh : 0 < h) (hn : h<n) (hm : 0<M)
    (S R : Cube n → ℝ) (hs : ∀ E ∈ level n h, 0 ≤ S E)
    (cost : ∀ C ∈ level n h, ((n-h:ℕ):ℝ) * h * R C ≤
      ∑ E ∈ Incidence.near (level n h) C, S E)
    {J : ℝ} (hD : 0 < D) (hD' : bound/M ≤ D) (hJ : 0 ≤ J)
    (hμ : (2:ℝ)^j / M * (n-j).choose (h-j) ≤ (n.choose h:ℝ)*μ)
    (hedge : ∀ E ∈ level n h, Real.exp (S E) - 1 ≤
      rawW B M E * tilt D (weighted B L M E) * J) :
    (∑ C ∈ level n h, Real.exp (R C)) ≤ (n.choose h:ℝ) * (1+μ*J) := by
  rw [←card_level]
  refine terminal_budget S R _ _ hh hn hs cost hD hJ ?_ (mixed good hj hn.le hm hD') hedge
  rw [rawW_sum good hj,card_level]
  exact hμ

end
end TreeAudit.Moment

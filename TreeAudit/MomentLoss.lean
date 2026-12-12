import TreeAudit.MomentMean

/-!
The descending adjacent differences of reciprocal binomial coefficients
give endpoint constraints, including an exact correction at zero misses.
-/
namespace TreeAudit.Moment
open Finset Route Assemble Swap
open scoped Classical
noncomputable section

def gap (L k : ℕ) : ℝ := coeff L k - coeff L (k+1)
def offset (L k : ℕ) : ℝ := coeff L k + gap L k * k
def residual (L k j : ℕ) (M m : ℝ) : ℝ := ((2:ℝ)^j/M)*(offset L k - gap L k * m)

theorem gap_nn (L k : ℕ) : 0 ≤ gap L k :=
  sub_nonneg.mpr (coeff_mono L (Nat.le_succ _))

theorem gap_mono (L : ℕ) : Antitone (gap L) := by
  intro a b hab
  apply le_of_mul_le_mul_left _ (show 0 < ((a+1:ℕ):ℝ) by positivity)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ hab))
    (gap_nn _ _)).trans ?_
  rw [gap,gap,coeff_step,coeff_step]
  exact mul_le_mul_of_nonneg_left (coeff_mono L (Nat.succ_le_succ hab)) (Nat.cast_nonneg _)

theorem supporting (L k r : ℕ) :
    offset L k - gap L k * r ≤ coeff L r := by
  unfold offset
  rcases le_total k r with h|h
  · induction r,h using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have z := gap_mono L hi
      unfold gap at *
      push_cast
      linarith only [z,ih]
  · induction h using Nat.decreasingInduction with
    | self => simp
    | of_succ i hi ih =>
      have z := gap_mono L hi.le
      unfold gap at *
      push_cast at ih
      linarith only [z,ih]

variable {n h j L : ℕ} {δ M m z : ℝ} {B : Family n} {E : Cube n}

/-- A condition for each endpoint admitting at least one initial label.
Endpoints with no such label have zero cost, so no condition is needed. -/
def MeanMiss (B : Family n) (h : ℕ) (m : ℝ) : Prop :=
  ∀ E ∈ level n h, PrefixBridge.Reachable B E →
    ∑ X ∈ B, ((X \ E).card:ℝ) ≤ (B.card:ℝ) * m

theorem loss (L k : ℕ) (hm : 0 < M) (hc : B.card = 2^j)
    (miss : ∑ X ∈ B, ((X \ E).card:ℝ) ≤ (B.card:ℝ) * m) :
    (1-offset L k)*rawW B M E + residual L k j M m ≤ weighted B L M E := by
  have term (X) (_hx : X ∈ B) :
      (if X ⊆ E then 1-offset L k else 0) +
         (offset L k - gap L k * (X \ E).card) ≤ coeff L (X \ E).card := by
    by_cases h : X ⊆ E
    · simp [h,sdiff_eq_empty_iff_subset.mpr h,coeff]
    · rw [if_neg h,zero_add]
      exact supporting _ _ _
  have s := sum_le_sum term
  rw [sum_add_distrib,←sum_filter,sum_const,sum_sub_distrib,←mul_sum,
    sum_const,nsmul_eq_mul,nsmul_eq_mul] at s
  have tm := mul_le_mul_of_nonneg_left miss (gap_nn L k)
  rw [hc] at s tm
  push_cast at s tm
  have z := mul_le_mul_of_nonneg_left
      ((add_le_add le_rfl (sub_le_sub_left tm _)).trans s) (inv_pos.mpr hm).le
  rw [weighted,smoothed,zero_add,rawW,residual]
  refine le_trans (le_of_eq ?_) z
  ring

theorem kernel_at_top (B : Family n) (L : ℕ) (δ M : ℝ) (he : E.card = h) :
    PrefixBridge.H B h L δ M E = (δ + weighted B L M E)⁻¹ := by
  have hs : supersets h E = {E} := by
    ext X
    rw [mem_sup,mem_singleton]
    constructor
    · rintro ⟨s,hx⟩
      exact (eq_of_subset_of_card_le s (hx.trans he.symm).le).symm
    · rintro rfl
      exact ⟨Subset.rfl,he⟩
  simp [PrefixBridge.H,Swap.cond,hs,weighted_add]

theorem cap (k : ℕ) (hd : 0 < δ) (hm : 0 < M) (hc : B.card = 2^j)
    (he : E.card = h)
    (miss : ∑ X ∈ B, ((X \ E).card:ℝ) ≤ (B.card:ℝ) * m)
    (hz : z ≤ δ * PrefixBridge.H B h L δ M E)
    (ha : offset L k < 1) (hr : 0 ≤ residual L k j M m) :
    rawW B M E * PrefixBridge.H B h L δ M E ≤
        (1 - z*(1 + residual L k j M m/δ))/(1-offset L k) := by
  have hpos := PrefixBridge.H_pos B L hd hm he.le
    (show h ≤ n by rw [←he]; exact E.card_le_univ.trans_eq (Fintype.card_fin n))
  have hs := mul_le_mul_of_nonneg_right (loss L k hm hc miss) hpos.le
  have hzz := mul_le_mul_of_nonneg_right hz
    (add_nonneg zero_le_one (div_nonneg hr hd.le))
  rw [mul_add (δ * _),mul_one,←mul_div_assoc] at hzz
  have cancel : δ * PrefixBridge.H B h L δ M E * residual L k j M m / δ =
       PrefixBridge.H B h L δ M E * residual L k j M m := by field_simp; ring
  have eq : (δ+weighted B L M E)*PrefixBridge.H B h L δ M E = 1 := by
    rw [kernel_at_top B L δ M he,mul_inv_cancel₀]
    exact (add_pos_of_pos_of_nonneg hd (weighted_nonneg B L hm E)).ne'
  rw [le_div_iff₀ (sub_pos.mpr ha)]
  linarith only [hs,hzz,cancel,eq]

end
end TreeAudit.Moment

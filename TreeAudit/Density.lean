import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open Finset
namespace TreeAudit.Density

/-! Section A8. Real arithmetic for a family of retained parents.
No assumptions are made here about the way the family was sampled. -/

variable {ι : Type*}

/-- Cauchy with the diagonal removed. -/
theorem excessPairs (S : Finset ι) (m : ι → ℝ) (hs : 0 < (S.card : ℝ)) :
    (∑ s ∈ S, m s) ^ 2 / (S.card : ℝ) - ∑ s ∈ S, m s ≤
      ∑ s ∈ S, m s * (m s - 1) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S m (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at hc
  simp only [mul_sub, mul_one, ← sq, sum_sub_distrib]
  exact sub_le_sub ((div_le_iff₀ hs).mpr hc) le_rfl

/-- The scalar supporting line of the exponential at an arbitrary real exponent. -/
theorem tangent {q b x : ℝ} (hq : 0 < q) :
    q ^ b * (1 + Real.log q * (x-b)) ≤ q ^ x := by
  rw [Real.rpow_def_of_pos hq b, Real.rpow_def_of_pos hq x]
  calc
    _ ≤ Real.exp (Real.log q * b) * Real.exp (Real.log q * (x-b)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- A lower bound for the sum over all centers via the tangent inequality
on a retained subset. This includes the Jensen step in the manuscript. -/
theorem aggregate (J C : Finset ι) (Z : ι → ℕ) {q L b : ℝ}
    (hJC : J ⊆ C) (hq : 1 < q) (hJ : L ≤ (J.card : ℝ))
    (hmean : b * (J.card : ℝ) ≤ ∑ i ∈ J, (Z i : ℝ)) :
    L * q ^ b ≤ ∑ i ∈ C, q ^ Z i := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 ≤ Real.log q := (Real.log_pos hq).le
  have hsum : L ≤ ∑ i ∈ J, (1 + Real.log q * ((Z i : ℝ)-b)) := by
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    apply hJ.trans
    exact le_add_of_nonneg_right (mul_nonneg hlog (sub_nonneg.mpr (by rwa [mul_comm b] at hmean)))
  calc
    _ ≤ (∑ i ∈ J, (1 + Real.log q * ((Z i : ℝ)-b))) * q ^ b :=
      mul_le_mul_of_nonneg_right hsum (Real.rpow_pos_of_pos hq0 b).le
    _ ≤ ∑ i ∈ J, q ^ Z i := by
      rw [mul_comm, mul_sum]
      apply sum_le_sum
      intro i _
      rw [← Real.rpow_natCast]
      exact tangent hq0
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hJC (fun _ _ _ => pow_nonneg hq0.le _)


variable {σ : Type*} [DecidableEq ι] [DecidableEq σ]

/-- m_S, counting members of the retained family using each column. -/
def load (J : Finset ι) (N : ι → Finset σ) (s : σ) : ℝ :=
  ∑ i ∈ J, if s ∈ N i then (1 : ℝ) else 0

omit [DecidableEq ι] in
theorem load_total (J : Finset ι) (S : Finset σ) (N : ι → Finset σ)
    {g : ℕ} (hs : ∀ i ∈ J, N i ⊆ S) (hg : ∀ i ∈ J, (N i).card = g) :
    ∑ s ∈ S, load J N s = (g : ℝ) * (J.card : ℝ) := by
  unfold load
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ J, (g : ℝ) := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      have ee : S.filter (fun s => s ∈ N i) = N i := by
        ext s
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun h => hs i hi h
      simp [ee, hg i hi]
    _ = _ := by simp [mul_comm]

/-- Every retained row has g outgoing columns. Two distinct rows can
share at most one column, and only if they are counted as neighbors. -/
theorem pair_bound (J : Finset ι) (S : Finset σ) (N : ι → Finset σ)
    (near : ι → Finset ι) {g : ℕ}
    (hg : ∀ i ∈ J, (N i).card = g)
    (hone : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (N i ∩ N j).card ≤ 1)
    (hnear : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (N i ∩ N j).Nonempty → j ∈ near i) :
    ∑ s ∈ S, load J N s ^ 2 ≤
      (g : ℝ) * (J.card : ℝ) + ∑ i ∈ J, ((near i).card : ℝ) := by
  let w (i : ι) (s : σ) : ℝ := if s ∈ N i then 1 else 0
  have point (i : ι) (hi : i ∈ J) (j : ι) (hj : j ∈ J) :
      ∑ s ∈ S, w i s * w j s ≤ (if j = i then (g : ℝ) else 0) +
         (if j ∈ near i then (1 : ℝ) else 0) := by
    have bound : ∑ s ∈ S, w i s * w j s ≤ ((N i ∩ N j).card : ℝ) := by
      calc
        _ = ∑ s ∈ S, if s ∈ N i ∩ N j then (1 : ℝ) else 0 := by
          apply sum_congr rfl
          intro s _
          by_cases h : s ∈ N i <;> simp [w, h]
        _ = ((S.filter (fun s => s ∈ N i ∩ N j)).card : ℝ) := by
          rw [← sum_filter]; simp
        _ ≤ _ := Nat.cast_le.mpr (card_le_card (fun _ a => (mem_filter.mp a).2))
    apply bound.trans
    by_cases e : j = i
    · subst j
      simp only [inter_self, hg i hi, if_true]
      split <;> simp
    · rw [if_neg e,zero_add]
      by_cases h : (N i ∩ N j).Nonempty
      · rw [if_pos (hnear i hi j hj (Ne.symm e) h)]
        exact_mod_cast hone i hi j hj (Ne.symm e)
      · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
        split <;> simp
  calc
    _ = ∑ i ∈ J, ∑ j ∈ J, ∑ s ∈ S, w i s * w j s := by
      simp only [load, sq, sum_mul, mul_sum, w]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => mul_comm _ _
    _ ≤ ∑ i ∈ J, ∑ j ∈ J, ((if j = i then (g : ℝ) else 0) +
          (if j ∈ near i then (1 : ℝ) else 0)) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => point i hi j hj
    _ ≤ ∑ i ∈ J, ((g : ℝ) + ((near i).card : ℝ)) := by
      apply sum_le_sum
      intro i hi
      rw [sum_add_distrib, sum_ite_eq' J i, if_pos hi, ← sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add le_rfl (Nat.cast_le.mpr (card_le_card (fun _ a => (mem_filter.mp a).2)))
    _ = _ := by simp [sum_add_distrib,mul_comm]


/-- Double counting shared columns gives the average in A8. -/
theorem density (J : Finset ι) (S : Finset σ) (N : ι → Finset σ)
    (near : ι → Finset ι) {g : ℕ} {r : ℝ}
    (hS : 0 < (S.card : ℝ))
    (hs : ∀ i ∈ J, N i ⊆ S) (hg : ∀ i ∈ J, (N i).card = g)
    (hone : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (N i ∩ N j).card ≤ 1)
    (hnear : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (N i ∩ N j).Nonempty → j ∈ near i)
    (hratio : r * (S.card : ℝ) ≤ (J.card : ℝ)) :
    ((g : ℝ)^2 * r - (g : ℝ)) * (J.card : ℝ) ≤ ∑ i ∈ J, ((near i).card : ℝ) := by
  have hc := excessPairs S (load J N) hS
  have hp := pair_bound J S N near hg hone hnear
  have ht := load_total J S N hs hg
  rw [ht, show (∑ s ∈ S, load J N s * (load J N s - 1)) =
      (∑ s ∈ S, load J N s ^ 2) - ∑ s ∈ S, load J N s by
        simp only [mul_sub,mul_one,← sq,sum_sub_distrib], ht] at hc
  have haux : (g : ℝ)^2 * r * (J.card : ℝ) ≤
      ((g : ℝ)*(J.card : ℝ))^2 / (S.card : ℝ) := by
    apply (le_div_iff₀ hS).mpr
    have h := mul_le_mul_of_nonneg_left hratio
      (show 0 ≤ (g : ℝ)^2 * (J.card : ℝ) by positivity)
    linarith
  linarith

/-- The loss budget from A7, using only products, with no rounding. -/
theorem after_loss {L e κ u j s : ℝ}
    (hL : 0 < L) (he : 0 ≤ e) (hle : e ≤ L)
    (hu : L ≤ u) (hr : κ * s / 2 ≤ u) (hlost : u - e ≤ j) :
    L-e ≤ j ∧ κ/2 * (1-e/L) * s ≤ j := by
  have hsub : 0 ≤ 1 - e/L := sub_nonneg.mpr ((div_le_one hL).mpr hle)
  have hmult := mul_le_mul_of_nonneg_right hr hsub
  have hsub2 : u*(1-e/L) ≤ u-e := by
    have h : e ≤ u * (e/L) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hL).mpr (by nlinarith)
    linarith
  constructor
  · linarith
  · linarith

/-- The total potential is at least the minimum of the candidate family,
provided one candidate has the Hall size and loss inequalities of A7. -/
theorem hallLower (J C : Finset ι) (S : Finset σ) (N : ι → Finset σ)
    (near : ι → Finset ι) (candidates : Finset ℝ) (hne : candidates.Nonempty)
    {g : ℕ} {U L e κ u : ℝ}
    (hU : 0 < U) (hL : 0 < L) (he : 0 ≤ e) (hle : e ≤ L)
    (hu : L ≤ u) (hr : κ * (S.card : ℝ) / 2 ≤ u) (hlost : u - e ≤ (J.card : ℝ))
    (hJC : J ⊆ C)
    (hS : 0 < (S.card : ℝ))
    (hs : ∀ i ∈ J, N i ⊆ S) (hg : ∀ i ∈ J, (N i).card = g)
    (hone : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (N i ∩ N j).card ≤ 1)
    (hnear : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (N i ∩ N j).Nonempty → j ∈ near i)
    (hvalue : (L-e)*(1+U) ^ ((g : ℝ)^2*κ/2*(1-e/L)-(g : ℝ)) ∈ candidates) :
    candidates.min' hne ≤ ∑ i ∈ C, (1+U) ^ (near i).card := by
  obtain ⟨hJ,hratio⟩ := after_loss hL he hle hu hr hlost
  have hmean := density J S N near hS hs hg hone hnear hratio
  refine (Finset.min'_le _ _ hvalue).trans ?_
  refine aggregate J C (fun i => (near i).card) hJC (by linarith) hJ ?_
  linarith

end TreeAudit.Density

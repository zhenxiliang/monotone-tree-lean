import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The row-product estimate in A10 and affine interpolation in A12. -/
noncomputable section
open Finset
namespace TreeAudit.Branch

/-- Polynomial extension, so the definition also covers m = 0. -/
def psi (k : ℕ) (x m : ℝ) : ℝ :=
  ∑ i ∈ range k, (x / k) * (1 + m * x / k)^i

theorem mul_psi (k : ℕ) (x m : ℝ) :
    m * psi k x m = (1 + m * x / k)^k - 1 := by
  have aux (n : ℕ) :
      m * (∑ i ∈ range n, (x / k) * (1 + m * x / k)^i) =
        (1 + m * x / k)^n - 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  exact aux k

theorem psi_eq (k : ℕ) (x m : ℝ) (hm : m ≠ 0) :
    psi k x m = ((1 + m * x / k)^k - 1) / m := by
  rw [eq_div_iff hm, mul_comm, mul_psi]

theorem psi_zero (k : ℕ) (hk : 0 < k) (x : ℝ) : psi k x 0 = x := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  simp [psi, nsmul_eq_mul]
  field_simp

theorem psi_mono (k : ℕ) {x y m n : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hxy : x ≤ y) (hmn : m ≤ n) : psi k x m ≤ psi k y n := by
  have hy := hx.trans hxy
  refine sum_le_sum (fun i hi => ?_)
  apply mul_le_mul (div_le_div_of_nonneg_right hxy (by positivity)) _ (by positivity)
    (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul hmn hxy hx (hm.trans hmn))
    (by positivity)) _

def mix (u a b : ℝ) := (1-u)*a+u*b
private theorem mix_nn {u a b : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix u a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hv) ha) (mul_nonneg hu hb)

private theorem mix_mul {u a b c d : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hab : a ≤ b) (hcd : c ≤ d) :
    mix u a b * mix u c d ≤ mix u (a*c) (b*d) := by
  have h := mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hv))
    (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))
  unfold mix
  nlinarith only [h]

private theorem mix_pow {u a b : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (ha : 0 ≤ a)
    (hab : a ≤ b) (i : ℕ) :
    (mix u a b)^i ≤ mix u (a^i) (b^i) := by
  have hnn := mix_nn hu hv ha (ha.trans hab)
  induction i with
  | zero => simp [mix]
  | succ i ih =>
    rw [pow_succ, pow_succ a, pow_succ b]
    exact (mul_le_mul_of_nonneg_right ih hnn).trans
      (mix_mul hu hv (pow_le_pow_left₀ ha hab _) hab)

/-- The paired affine inputs can have different slopes, including zero. -/
theorem psi_chord (k : ℕ) {u x y m n : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hxy : x ≤ y) (hmn : m ≤ n) :
    psi k (mix u x y) (mix u m n) ≤ mix u (psi k x m) (psi k y n) := by
  have hy := hx.trans hxy
  have hn := hm.trans hmn
  have hp : 0 ≤ mix u x y := mix_nn hu hv hx hy
  have hq : 0 ≤ mix u m n := mix_nn hu hv hm hn
  have hmn' : 1 + m*x/k ≤ 1 + n*y/k := by
    gcongr
  have hprod : 1 + mix u m n * mix u x y / k ≤ mix u (1+m*x/k) (1+n*y/k) := by
    calc
      _ ≤ 1 + mix u (m*x) (n*y) / k := by
        exact add_le_add_left (div_le_div_of_nonneg_right (mix_mul hu hv hmn hxy)
          (by positivity)) _
      _ = _ := by unfold mix; ring
  unfold psi
  conv => rhs; unfold mix
  rw [mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum (fun i hi => ?_)
  have heq : mix u x y / k = mix u (x/k) (y/k) := by unfold mix; ring
  rw [heq]
  have hpow := (pow_le_pow_left₀ (by positivity) hprod i).trans
    (mix_pow hu hv (by positivity) hmn' i)
  exact (mul_le_mul_of_nonneg_left hpow (by rw [← heq]; positivity)).trans
    (mix_mul hu hv (div_le_div_of_nonneg_right hxy (by positivity))
      (pow_le_pow_left₀ (by positivity) hmn' i))


/-- A10. Zero terms can be included to bring the number of summands to N. -/
theorem row_jensen {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (k : ℕ) (q x : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (1 + (∑ i ∈ s, q i * x i) / k)^k - 1 ≤
      ∑ i ∈ s, q i * psi k (x i) (s.card * q i) := by
  let N : ℝ := s.card
  have hn : 0 < N := by
    unfold N
    exact_mod_cast Finset.card_pos.mpr hs
  let y (i : ι) := 1 + N * q i * x i / k
  have hmem (i : ι) (hi : i ∈ s) : y i ∈ Set.Ici (0 : ℝ) := by
    rw [Set.mem_Ici]
    have hqi := hq i hi
    have hxi := hx i hi
    unfold y
    positivity
  have hw : (∑ _i ∈ s, N⁻¹) = (1 : ℝ) := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn.ne'
  have hav : ∑ i ∈ s, N⁻¹ * y i = 1 + (∑ i ∈ s, q i * x i) / k := by
    calc
      _ = ∑ i ∈ s, (N⁻¹ + q i*x i / k) := by
        refine sum_congr rfl (fun i hi => ?_)
        unfold y
        rw [mul_add, mul_one, ← mul_div_assoc, ← mul_assoc, ← mul_assoc,
          inv_mul_cancel₀ hn.ne', one_mul]
      _ = _ := by simp only [sum_add_distrib, hw, div_eq_mul_inv, ← sum_mul]
  have hsum : ∑ i ∈ s, N⁻¹ * y i ^ k =
      1 + ∑ i ∈ s, q i * psi k (x i) (s.card * q i) := by
    calc
      _ = ∑ i ∈ s, (N⁻¹ + q i * psi k (x i) (N*q i)) := by
        refine sum_congr rfl (fun i hi => ?_)
        have hyp : y i ^ k = 1 + N * q i * psi k (x i) (N*q i) := by
          rw [mul_psi]; unfold y; ring
        rw [hyp, mul_add, mul_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
      _ = _ := by rw [sum_add_distrib, hw]
  have hj := (convexOn_pow (𝕜 := ℝ) k).map_sum_le (w := fun _ : ι => N⁻¹)
    (fun _ _ => (inv_nonneg.mpr hn.le)) hw hmem
  simp only [smul_eq_mul] at hj
  rw [hav, hsum] at hj
  linarith only [hj]

/-- A10. The set s may contain padding entries with p i = 0. -/
theorem row_amgm {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    ∏ i ∈ s, (1+p i) ≤ (1 + (∑ i ∈ s, p i) / s.card)^s.card := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hw : (∑ _i ∈ s, (s.card:ℝ)⁻¹) = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hpos (i : ι) (hi : i ∈ s) : 0 ≤ 1 + p i := by
    have hi' := hp i hi
    positivity
  have ha := Real.geom_mean_le_arith_mean_weighted s
    (fun _ => (s.card:ℝ)⁻¹) (fun i => 1+p i) (fun _ _ => inv_nonneg.mpr hn.le) hw hpos
  have hnn : 0 ≤ ∏ i ∈ s, (1+p i)^((s.card:ℝ)⁻¹) :=
    prod_nonneg (fun i hi => Real.rpow_nonneg (hpos i hi) _)
  have hpow := pow_le_pow_left₀ hnn ha s.card
  rw [← Finset.prod_pow] at hpow
  have hr : (∑ i ∈ s, (s.card:ℝ)⁻¹ * (1+p i)) = 1 + (∑ i ∈ s, p i)/s.card := by
    simp only [mul_add, mul_one, sum_add_distrib, hw, ← mul_sum, div_eq_mul_inv]
    rw [mul_comm]
  rw [hr] at hpow
  refine le_trans (le_of_eq ?_) hpow
  exact prod_congr rfl (fun i hi =>
    (Real.rpow_inv_natCast_pow (hpos i hi) (Finset.card_pos.mpr hs).ne').symm)

/-- A10-A12 combined. The index set s represents one-step choices, t the
    endpoints. The affine bounds and the interpolation parameter are allowed
    to depend on the endpoint. The path counts and conditional averages
    supplying the hypotheses are separate combinatorial obligations. -/
theorem row_transfer {ι τ : Type*} (s : Finset ι) (hs : s.Nonempty)
    (t : Finset τ) (ht : t.Nonempty) (p : ι → ℝ)
    (q x u x₀ x₁ m₀ m₁ : τ → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ t, 0 ≤ q i) (hx : ∀ i ∈ t, 0 ≤ x i)
    (hsum : ∑ i ∈ s, p i ≤ ∑ i ∈ t, q i * x i)
    (hu : ∀ i ∈ t, 0 ≤ u i ∧ u i ≤ 1)
    (hX : ∀ i ∈ t, 0 ≤ x₀ i ∧ x₀ i ≤ x₁ i)
    (hM : ∀ i ∈ t, 0 ≤ m₀ i ∧ m₀ i ≤ m₁ i)
    (hxu : ∀ i ∈ t, x i ≤ mix (u i) (x₀ i) (x₁ i))
    (hmu : ∀ i ∈ t, t.card * q i ≤ mix (u i) (m₀ i) (m₁ i)) :
    ∏ i ∈ s, (1+p i) ≤ 1 + ∑ i ∈ t,
      q i * mix (u i) (psi s.card (x₀ i) (m₀ i)) (psi s.card (x₁ i) (m₁ i)) := by
  apply (row_amgm s hs p hp).trans
  have hpsum : 0 ≤ ∑ i ∈ s, p i := sum_nonneg hp
  have step : (1 + (∑ i ∈ s, p i) / s.card)^s.card ≤
      (1 + (∑ i ∈ t, q i*x i) / s.card)^s.card := by
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add_left (div_le_div_of_nonneg_right hsum (by positivity)) _) _
  apply step.trans
  have hj := row_jensen t ht s.card q x hq hx
  conv => rhs; rw [add_comm]
  rw [← sub_le_iff_le_add]
  refine hj.trans (sum_le_sum ?_)
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hq i hi)
  exact (psi_mono s.card (hx i hi) (mul_nonneg (by positivity) (hq i hi))
    (hxu i hi) (hmu i hi)).trans
      (psi_chord s.card (hu i hi).1 (hu i hi).2 (hX i hi).1 (hM i hi).1 (hX i hi).2 (hM i hi).2)


/-- A11, finite aggregation. For each contributing prefix a the set hit a
    contains the exceptional next coordinates. At most j of the r coordinates
    can be exceptional. The hypothesis for a hit uses z = (n-h)/(h-i). -/
theorem conditional_sum {ι τ : Type*} (s : Finset ι) (paths : Finset τ)
    (hit : τ → Finset ι) (w : τ → ℝ) (next : ι → τ → ℝ) (z : ℝ) (j : ℕ)
    (hz : 0 ≤ z) (hw : ∀ a ∈ paths, 0 ≤ w a)
    (hhit : ∀ a ∈ paths, hit a ⊆ s ∧ (hit a).card ≤ j)
    [DecidableEq ι]
    (hchild : ∀ y ∈ s, ∀ a ∈ paths, next y a ≤
      w a + if y ∈ hit a then z * w a else 0) :
    ∑ y ∈ s, ∑ a ∈ paths, next y a ≤
      ((s.card:ℝ) + (min j s.card:ℕ)*z) * ∑ a ∈ paths, w a := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum ?_
  intro a ha
  have hbound : ((hit a).card:ℝ) ≤ (min j s.card:ℕ) := by
    exact_mod_cast le_min (hhit a ha).2 (card_le_card (hhit a ha).1)
  have hf : s.filter (fun y => y ∈ hit a) = hit a := by
    ext y
    rw [mem_filter]
    exact ⟨And.right, fun h => ⟨(hhit a ha).1 h,h⟩⟩
  refine (sum_le_sum (fun y hy => hchild y hy a ha)).trans ?_
  rw [sum_add_distrib, ← sum_filter, hf, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    add_mul, mul_assoc _ z]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hbound (mul_nonneg hz (hw a ha))) _

/-- A11, evaluation of a nondecreasing affine bound.  If the scaled
    coefficient reaches one, we conservatively use the constant upper
    endpoint (the argument u is no longer usable as an upper bound). -/
theorem conditional_mix {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {u a b R : ℝ} (hab : a ≤ b) (hf : ∀ y ∈ s, f y ≤ 1)
    (hscale : ∑ y ∈ s, f y ≤ (s.card:ℝ)*(R*u)) :
    ∑ y ∈ s, mix (f y) a b ≤ (s.card:ℝ)*(if R < 1 then mix (R*u) a b else b) := by
  split
  · have heq : ∀ r, mix r a b = a + r * (b-a) := by intro r; unfold mix; ring
    simp only [heq, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, mul_add, ← mul_assoc]
    rw [mul_assoc (s.card:ℝ) R u]
    exact add_le_add_left (mul_le_mul_of_nonneg_right hscale (sub_nonneg.mpr hab)) _
  · have h : ∀ y ∈ s, mix (f y) a b ≤ b := by
      intro y hy
      unfold mix
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hf y hy)) (sub_nonneg.mpr hab)]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

end TreeAudit.Branch

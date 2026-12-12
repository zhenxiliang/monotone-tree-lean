import TreeAudit.LowerLogarithms
import TreeAudit.FlatHall

/-! A size discount for each terminal Hall witness. At least three terms
of its tail survive on a ground set of size below twice the rank. -/
namespace TreeAudit.LowerHall
open Finset Candidate FlatHall LowerLogarithms
noncomputable section

variable {n g t x : ℕ}

theorem two_terms (hg : 20 ≤ g) (hx : x < 2*g) :
    2 * denominator x g ≤ numerator true x g := by
  have a : 2*x.choose (g-1) ≤ 3*x.choose (g-2) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<g-1 by omega)
    have h := Nat.choose_succ_right_eq x (g-2)
    rw [show g-2+1=g-1 by omega] at h
    rw [mul_assoc,h,mul_assoc]
    linarith only [Nat.mul_le_mul_left (x.choose (g-2))
      (show 2*(x-(g-2)) ≤ 3*(g-1) by omega)]
  have b : x.choose (g-2) ≤ 2*x.choose (g-3) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<g-2 by omega)
    have h := Nat.choose_succ_right_eq x (g-3)
    rw [show g-3+1=g-2 by omega] at h
    rw [h,mul_assoc]
    linarith only [Nat.mul_le_mul_left (x.choose (g-3))
      (show x-(g-3) ≤ 2*(g-2) by omega)]
  unfold denominator numerator
  rw [if_pos rfl,show g=g-3+1+1+1 by omega]
  rw [sum_range_succ,sum_range_succ,sum_range_succ]
  rw [show g-3+1+1+1-1=g-1 by omega,show g-3+1+1=g-1 by omega,show g-3+1=g-2 by omega]
  omega

theorem eligible_large (hg : 20 ≤ n-t) (hx : Eligible n t true x) : 2*(n-t) ≤ x := by
  let g := n-t
  have gx : g ≤ x := hx.1
  by_contra! small
  have cap : 2 ≤ ratio true x g := by
    have den : 0 < denominator x g := Nat.choose_pos (by omega)
    apply (le_div_iff₀ (Nat.cast_pos.mpr den)).mpr
    exact_mod_cast two_terms hg small
  have fact : ((x-g+1:ℕ):ℝ) ≤ g := by
    exact_mod_cast (show x-g+1 ≤ g by unfold g at *;omega)
  have bound : (g:ℝ)*ratio true x g < 2*((x-g+1:ℕ):ℝ) := hx.2.2.1
  linarith only [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg g),fact,bound]

theorem central (hg : 20 ≤ g) (hx : 2*g ≤ x) (hxn : x ≤ n) :
    2^(2*(g-1)) ≤ n*(x-1).choose (g-1) := by
  rw [← Nat.sum_range_choose]
  have base (i : ℕ) (_ : i ∈ range (2*(g-1)+1)) :
      (2*(g-1)).choose i ≤ (x-1).choose (g-1) := by
    have h := Nat.choose_le_middle i (2*(g-1))
    rw [show 2*(g-1)/2=g-1 by omega] at h
    exact h.trans (Nat.choose_le_choose _ (by omega))
  apply (sum_le_card_nsmul _ _ _ base).trans
  rw [card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem log_half : (69:ℝ)/100 < Real.log 2 := by
  have h := lower (a:=69) (b:=100) (r:=256) (x:=2) (y:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem large_cutoff (hn : 1300 ≤ n) (hg : 226*n ≤ 1000*(n-t))
    (hx : Eligible n t true x) :
    Real.exp (3/10*n) ≤ cutoff true x (n-t) := by
  let g := n-t
  have h1 : 20 ≤ g := by unfold g;omega
  have h2 := eligible_large h1 hx
  have h3 : 2*g ≤ x := h2
  have h4 : (0:ℝ)<(x-1).choose (g-1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h5 : (1300:ℝ) ≤ n := by exact_mod_cast hn
  have h6 : (226:ℝ)*n ≤ 1000*g := by exact_mod_cast hg
  have h7 : (0:ℝ)<n := by linarith
  have h8 : (2:ℝ)^(2*(g-1)) ≤ n*((x-1).choose (g-1):ℝ) :=
    by exact_mod_cast central h1 h3 hx.2.1
  have h9 := Real.log_le_log (by positivity) h8
  rw [Real.log_pow,Real.log_mul h7.ne' h4.ne'] at h9
  have h10 := mul_lt_mul_of_pos_left log_half
    (show (0:ℝ)<((2*(g-1):ℕ):ℝ) by exact_mod_cast (show 0<2*(g-1) by omega))
  push_cast [show 1 ≤ g by omega] at h9 h10
  have cap : 1 ≤ ratio true x g := by
    have den : 0 < denominator x g := Nat.choose_pos (by omega)
    apply (one_le_div (Nat.cast_pos.mpr den)).mpr
    apply Nat.cast_le.mpr
    unfold numerator
    rw [if_pos rfl]
    exact single_le_sum (f:=fun i => x.choose i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  apply le_trans _ (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left h4.le cap) (by norm_num : (0:ℝ)≤2))
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [Real.log_div h4.ne' (by norm_num)]
  linarith only [h9,h10,LowerTerminal.log_two,log_large h5,h5,h6]

theorem fee {K u : ℝ} (hn : 1300 ≤ n) (hg : 226*n ≤ 1000*(n-t))
    (hu : 0 ≤ u) (hk : K ≤ (G n (t+1):ℝ) / (n.choose (t+1):ℝ))
    (hx : Eligible n t true x) :
    ((0:ℕ):ℝ)+1 ≤ cutoff true x (n-t) ∧
    Real.exp (3/10*n) * price n t K u ≤ value (n-t) 0 u true x := by
  have bound : K ≤ ratio true x (n-t) := by
    apply hk.trans
    simpa using leaf_ratio (show 1 ≤ t+1 by omega) (by omega : t+1≤n)
      (by simpa using hx.1 : n-(t+1-1) ≤ x) hx.2.1
  refine ⟨(terminal_fee (by omega) hu hk hx).1,?_⟩
  unfold value price limit
  simp only [Nat.cast_zero,zero_div,sub_zero,mul_one]
  have hbase : 1 ≤ 1+u := by linarith
  refine mul_le_mul (large_cutoff hn hg hx) ?_ (by positivity)
    ((Real.exp_pos _).le.trans (large_cutoff hn hg hx))
  apply Real.rpow_le_rpow_of_exponent_le hbase
  have h := mul_le_mul_of_nonneg_left bound (sq_nonneg ((n-t:ℕ):ℝ))
  linarith

end
end TreeAudit.LowerHall

import TreeAudit.PowerMean
import Mathlib.Data.Nat.Choose.Vandermonde

/-! The fixed-size score can be smoothed without exceeding the
Bernoulli probability. For a>0 the strict hypergeometric gap has a
denominator at most n^(2*j), enough to pay for every nonzero miss. -/
namespace TreeAudit.PowerScore
open TreeAudit.Prefix TreeAudit.Swap Finset
noncomputable section

variable {n d i j a : ℕ}

def smoothing (n j : ℕ) := n^(2*j)

theorem strict_bin (hi : 0 < i) (hid : i ≤ d) (hdn : d < n)
    (ha : 1 ≤ a) (han : a ≤ n-i) :
    (d-i).choose a * n^a < (n-i).choose a * d^a := by
  induction a,ha using Nat.le_induction with
  | base =>
    rw [Nat.choose_one_right,Nat.choose_one_right,pow_one,pow_one]
    have hnn := Nat.mul_lt_mul_of_pos_right hdn hi
    have h1 := Nat.sub_add_cancel hid
    have h2 := Nat.sub_add_cancel (hid.trans hdn.le)
    nlinarith only [hnn,congrArg (fun x : ℕ => x*n) h1,congrArg (fun x : ℕ => x*d) h2]
  | succ a h ih =>
    have pos : 0 < (n-i-a)*d := Nat.mul_pos (by omega) (by omega)
    have step : (d-i-a)*n ≤ (n-i-a)*d := by
      rcases le_total (d-i) a with h1|h1
      · rw [Nat.sub_eq_zero_of_le h1,zero_mul];omega
      have h2 : a ≤ n-i := by omega
      rw [Nat.sub_mul, Nat.sub_mul (n-i), Nat.sub_mul d,Nat.sub_mul n]
      have eq : n*d=d*n := mul_comm _ _
      have h3 := Nat.mul_le_mul_left i hdn.le
      have h4 := Nat.mul_le_mul_left a hdn.le
      omega
    have hlt := Nat.mul_lt_mul_of_lt_of_le (ih (by omega)) step pos
    have recur (u v : ℕ) :
        (a+1)*(u.choose (a+1)*v^(a+1)) =
          (u.choose a*v^a)*((u-a)*v) := by
      rw [pow_succ]
      calc
        _ = u.choose (a+1)*(a+1)*(v^a*v) := by ring
        _ = _ := by rw [Nat.choose_succ_right_eq];ring
    apply Nat.lt_of_mul_lt_mul_left (a:=a+1)
    rwa [recur,recur]

theorem denom (ha : a ≤ j) (hn : 0 < n) :
    (n-i).choose a * n^a ≤ smoothing n j := by
  calc
    _ ≤ n^a*n^a := Nat.mul_le_mul_right _
      ((Nat.choose_le_choose _ (Nat.sub_le _ _)).trans (Nat.choose_le_pow _ _))
    _ = n^(a+a) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hn (show a+a ≤ 2*j by omega)

theorem vandermonde (hid : i ≤ d) (hdn : d ≤ n) (a : ℕ) :
    ∑ k ∈ range (a+1), ((n-d).choose k : ℝ) * (d-i).choose (a-k) =
      ((n-i).choose a : ℝ) := by
  have z := Nat.add_choose_eq (n-d) (d-i) a
  rw [show n-d+(d-i) = n-i by omega,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => (n-d).choose k * (d-i).choose l) a] at z
  exact_mod_cast z.symm

theorem scaled (hid : i ≤ d) (hdn : d ≤ n) (a L : ℕ) :
    (∑ k ∈ range (a+1), ((n-d).choose k : ℝ) * (d-i).choose (a-k) * coeff L k) ≤
      ((d-i).choose a : ℝ) + ((n-i).choose a:ℝ) * coeff L 1 := by
  let w := fun k => ((n-d).choose k:ℝ) * (d-i).choose (a-k)
  have term (k : ℕ) (_ : k ∈ range (a+1)) :
      w k * coeff L k ≤ (if k=0 then ((d-i).choose a:ℝ) else 0) + w k * coeff L 1 := by
    cases k with
    | zero =>
      have hz : w 0 = ((d-i).choose a:ℝ) := by simp [w]
      rw [hz,if_pos rfl,show coeff L 0 = 1 by simp [coeff],mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (coeff_pos _ _).le)
    | succ k =>
      rw [if_neg (by omega),zero_add]
      exact mul_le_mul_of_nonneg_left (coeff_mono L (by omega)) (by unfold w;positivity)
  have b := sum_le_sum term
  rw [sum_add_distrib,sum_ite_eq' _ 0 (fun _ => ((d-i).choose a:ℝ)),
    if_pos (mem_range.mpr (by omega)),← sum_mul] at b
  unfold w at b
  rwa [vandermonde hid hdn] at b

theorem score_bound (hi : 0 < i) (hid : i ≤ d) (hdn : d < n)
    (ha : a ≤ j) :
    score n d i (smoothing n j) a ≤ ((d:ℝ)/n)^a := by
  rcases Nat.eq_zero_or_pos a with h|h
  · subst a;simp [score,coeff]
  unfold score
  by_cases hn : a ≤ n-i
  · have p0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have c0 : 0 < ((n-i).choose a : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hd : ((d-i).choose a : ℝ)*n^a + 1 ≤ ((n-i).choose a : ℝ)*d^a := by
      exact_mod_cast (show (d-i).choose a*n^a+1 ≤ (n-i).choose a*d^a from
        strict_bin hi hid hdn h hn)
    have hb : ((n-i).choose a : ℝ)*n^a ≤ smoothing n j := by
      exact_mod_cast denom (i:=i) ha (show 0<n by omega)
    have pay : ((n-i).choose a : ℝ)*coeff (smoothing n j) 1*n^a ≤ 1 := by
      rw [mul_right_comm,coeff,Nat.choose_one_right,Nat.cast_add_one,← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr (by linarith)
    rw [div_pow,div_le_div_iff₀ c0 (by positivity)]
    apply (mul_le_mul_of_nonneg_right (scaled hid hdn.le a (smoothing n j)) (by positivity)).trans
    linarith only [pay,hd]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-i<a),Nat.cast_zero,div_zero]
    positivity

end
end TreeAudit.PowerScore

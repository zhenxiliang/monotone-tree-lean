import TreeAudit.LowerPathScale

/-! C5. Numeric bounds for the left endpoint of the middle interval,
the right endpoint, and the final fourteen terms. -/
namespace TreeAudit.LowerPathEnd
open TreeAudit.LowerBands TreeAudit.LowerEndpoint TreeAudit.LowerPathScale Finset
noncomputable section

variable {n t j v i B : ℕ}

/-- An integer comparison replaces differential estimates on the left tail. -/
theorem left_aux (hv : 105 ≤ v) :
    ((20:ℝ)/100)*(154*((v:ℝ)+1))^3*s^v < 1/20000 := by
  induction v,hv using Nat.le_induction with
  | base => norm_num [s]
  | succ v hv ih =>
    rw [pow_succ s]
    have hl : 10*((v:ℝ)+1+1) ≤ 11*((v:ℝ)+1) := by
      have : (105:ℝ) ≤ v := by exact_mod_cast hv
      linarith
    have hc : ((v:ℝ)+1+1)^3 * s ≤ ((v:ℝ)+1)^3 := by
      have hp := pow_le_pow_left₀ (by positivity) hl 3
      unfold s
      linarith only [hp,pow_nonneg (show 0 ≤ (v:ℝ)+1 by positivity) 3]
    have ps : 0 ≤ s^v := by unfold s; positivity
    rw [Nat.cast_add_one]
    linarith only [mul_le_mul_of_nonneg_right hc ps,ih]

theorem left (h : Safe n j B) (hn : 1300 ≤ n) :
    ((20:ℝ)/100)*(n:ℝ)^3 * s^(pivot n-j) < 1/20000 := by
  have hf := h.fits
  have hi : 105 ≤ pivot n-j ∧ n ≤ 154*(pivot n-j+1) := by unfold pivot;omega
  have hle : (n:ℝ) ≤ 154*(((pivot n-j:ℕ):ℝ)+1) := by exact_mod_cast hi.2
  apply lt_of_le_of_lt _ (left_aux hi.1)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg n) hle _) (by norm_num)) (by unfold s; positivity)

theorem right (hn : 1300 ≤ n) :
    ((20:ℝ)/100)*n^3 * (17*(32/(Z*n))^16) < 1/20000 := by
  have hn' : (1300:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have hz : 0 < Z := by norm_num [Z]
  calc
    _ = ((20:ℝ)/100)*17*(32/Z)^16 / n^13 := by field_simp;ring
    _ ≤ ((20:ℝ)/100)*17*(32/Z)^16 / 1300^13 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hn' _)
    _ < _ := by norm_num [Z]

/-- Single-weight upper bound, parameterized by the remaining number v. -/
theorem terminal_u (hn : 1300 ≤ n) (hg : Z*n ≤ (n:ℝ)-t) (hv : 1 ≤ v)
    (hi : v ≤ t) (htn : t ≤ n) :
    u n t (t-v) ≤ ((v:ℝ)+1)*(2*v/(Z*n))^v := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hz : 0 < Z := by norm_num [Z]
  have hv0 : 0 < (v:ℝ) := by exact_mod_cast hv
  have hr : 0 < Z*n/(v:ℝ) := by positivity
  have hl : Z*n/(v:ℝ)*(v:ℝ) ≤ ((n-(t-v)+1-v:ℕ):ℝ) := by
    rw [div_mul_cancel₀ _ hv0.ne',show n-(t-v)+1-v=n-t+1 by omega,
      Nat.cast_add_one,Nat.cast_sub htn]
    linarith
  have hlow := bin_lower (n:=n-(t-v)) hr.le (by omega) hl
  unfold u
  rw [show t-(t-v)=v by omega,show t+1-(t-v)=v+1 by omega,Nat.cast_add_one]
  calc
    _ ≤ ((v:ℝ)+1)*2^v/(Z*n/(v:ℝ))^v :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
    _ = _ := by rw [mul_div_assoc,← div_pow,div_div_eq_mul_div]

def price (v : ℕ) : ℝ := ((v:ℝ)+1)*(2*v*H/(Z*1300))^v

theorem term_price (hn : 1300 ≤ n) (hg : Z*n ≤ (n:ℝ)-t)
    (hv : 1 ≤ v) (hi : v ≤ t) (htn : t ≤ n) (e : ℕ) :
    u n t (t-v) * H^(v+e) ≤ price v * H^e := by
  rw [pow_add,← mul_assoc]
  have hz : 0 < Z := by norm_num [Z]
  have hh : 0 < H := by norm_num [H]
  have hin : (1300:ℝ) ≤ n := by exact_mod_cast hn
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (((v:ℝ)+1)*(2*v/(Z*n))^v)*H^v :=
      mul_le_mul_of_nonneg_right (terminal_u hn hg hv hi htn) (by positivity)
    _ = ((v:ℝ)+1)*(2*v*H/(Z*n))^v :=
      by rw [mul_assoc,← mul_pow,div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hin hz.le)) _) (by positivity)

theorem price_total :
    ∑ v ∈ Ico 2 16, price v < (830:ℝ)/1000000 := by
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,price,Z,H]

end
end TreeAudit.LowerPathEnd

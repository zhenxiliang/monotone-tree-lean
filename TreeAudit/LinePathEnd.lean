import TreeAudit.LinePathScale

/-! C5. Numeric bounds for the left endpoint of the middle interval,
the right endpoint, and the final fourteen terms. -/
namespace TreeAudit.LinePathEnd
open TreeAudit.LineBands TreeAudit.LineEndpoint TreeAudit.LinePathScale Finset
noncomputable section

variable {n t j v i B : ℕ}

/-- An integer comparison replaces differential estimates on the left tail. -/
theorem left_aux (hv : 53 ≤ v) :
    ((8:ℝ)/100)*(13*((v:ℝ)+1))^3*(1/10000*s^v) < 1/20000 := by
  induction v,hv using Nat.le_induction with
  | base => norm_num [s]
  | succ v hv ih =>
    rw [pow_succ s]
    have hl : 10*((v:ℝ)+1+1) ≤ 11*((v:ℝ)+1) := by
      have : (53:ℝ) ≤ v := by exact_mod_cast hv
      linarith
    have hc : ((v:ℝ)+1+1)^3 * s ≤ ((v:ℝ)+1)^3 := by
      have hp := pow_le_pow_left₀ (by positivity) hl 3
      unfold s
      linarith only [hp,pow_nonneg (show 0 ≤ (v:ℝ)+1 by positivity) 3]
    have ps : 0 ≤ s^v := by unfold s; positivity
    rw [Nat.cast_add_one]
    linarith only [mul_le_mul_of_nonneg_right hc ps,ih]

theorem left (h : Safe n j B) (hn : 650 ≤ n) :
    ((8:ℝ)/100)*(n:ℝ)^3 * (1/10000*s^(pivot n-j)) < 1/20000 := by
  have hf := h.fixed
  have hi : 53 ≤ pivot n-j ∧ n ≤ 13*(pivot n-j+1) := by unfold pivot;omega
  have hle : (n:ℝ) ≤ 13*(((pivot n-j:ℕ):ℝ)+1) := by exact_mod_cast hi.2
  apply lt_of_le_of_lt _ (left_aux hi.1)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg n) hle _) (by norm_num)) (by unfold s; positivity)

theorem right (hn : 650 ≤ n) :
    ((8:ℝ)/100)*n^3 * (17*(2/(Z*n))^16*20922789888000) < 1/20000 := by
  have hn' : (650:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  have hz : 0 < Z := by norm_num [Z]
  calc
    _ = ((8:ℝ)/100)*17*(2/Z)^16*20922789888000 / n^13 := by field_simp;ring
    _ ≤ ((8:ℝ)/100)*17*(2/Z)^16*20922789888000 / 650^13 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hn' _)
    _ < _ := by norm_num [Z]

/-- Single-weight upper bound, parameterized by the remaining number v. -/
theorem terminal_u (hn : 650 ≤ n) (hg : Z*n ≤ (n:ℝ)-t) (hv : 1 ≤ v)
    (hi : v ≤ t) (htn : t ≤ n) :
    u n t (t-v) ≤ ((v:ℝ)+1)*(2/(Z*n))^v*(v.factorial:ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hz : 0 < Z := by norm_num [Z]
  have fac : 0 < (v.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos v
  have hl : Z*n ≤ ((n-(t-v)+1-v:ℕ):ℝ) := by
    rw [show n-(t-v)+1-v=n-t+1 by omega,Nat.cast_add_one,Nat.cast_sub htn];linarith
  have hlow : (Z*n)^v/(v.factorial:ℝ) ≤ ((n-(t-v)).choose v:ℝ) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl v) fac.le).trans
      (Nat.pow_le_choose v (n-(t-v)) (α:=ℝ))
  unfold u
  rw [show t-(t-v)=v by omega,show t+1-(t-v)=v+1 by omega,Nat.cast_add_one]
  calc
    _ ≤ ((v:ℝ)+1)*2^v/((Z*n)^v/(v.factorial:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlow
    _ = _ := by rw [div_pow];field_simp

def price (v : ℕ) : ℝ := ((v:ℝ)+1)*(2*H/(Z*650))^v*(v.factorial:ℝ)

theorem term_price (hn : 650 ≤ n) (hg : Z*n ≤ (n:ℝ)-t)
    (hv : 1 ≤ v) (hi : v ≤ t) (htn : t ≤ n) (e : ℕ) :
    u n t (t-v) * H^(v+e) ≤ price v * H^e := by
  rw [pow_add,← mul_assoc]
  have hz : 0 < Z := by norm_num [Z]
  have hh : 0 < H := by norm_num [H]
  have hin : (650:ℝ) ≤ n := by exact_mod_cast hn
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (((v:ℝ)+1)*(2/(Z*n))^v*(v.factorial:ℝ))*H^v :=
      mul_le_mul_of_nonneg_right (terminal_u hn hg hv hi htn) (by positivity)
    _ = ((v:ℝ)+1)*(2*H/(Z*n))^v*(v.factorial:ℝ) :=
      by rw [mul_right_comm _ (v.factorial:ℝ),mul_assoc ((v:ℝ)+1),← mul_pow,div_mul_eq_mul_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hin hz.le)) _) (by positivity)) (Nat.cast_nonneg _)

theorem price_total :
    ∑ v ∈ Ico 3 16, price v < (110:ℝ)/1000000 := by
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ,price,Z,H,Nat.factorial]

end
end TreeAudit.LinePathEnd

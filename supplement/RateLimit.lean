import RateBinomial

/-! The sharp one-coordinate conjecture implies the precise asymptotic rate.
All comparisons hold for the original threshold, with an explicit error. -/
namespace MO168099
noncomputable section
open TreeAudit Real Filter Topology
variable {a : ℝ} {d n : ℕ}

theorem rate_lower (ha : Rate a) (d : ℕ) : a*d ≤ (threshold d:ℝ) := by
  let x := 1/(a-1)
  obtain ⟨h1,h2⟩ := optimal_x ha
  have hx : 1 < x := h1
  have xp := zero_lt_one.trans hx
  have e := log_le_log (show (0:ℝ) < (2*x)^d by positivity)
    (lower_expansion hx.le (threshold_spec d).2)
  rw [log_pow, log_pow, log_mul (by norm_num) xp.ne',
    show log 2+log x = a*log (1+x) from h2,← mul_assoc,mul_comm _ a] at e
  exact le_of_mul_le_mul_right e (log_pos (by linarith))

theorem rate_near (ha : Rate a) (hd : d < n) (h : n+1 ≤ 2*d)
    (small : G n d < 2^d) : ((n:ℝ)-a*d) * log 2 ≤ log (2*(d:ℝ)) := by
  let x := (d:ℝ)/(n-d:ℕ)
  have hx : 1 ≤ x := by
    apply (one_le_div (Nat.cast_pos.mpr (by omega : 0<n-d) : (0:ℝ)<(n-d:ℕ))).mpr
    exact Nat.cast_le.mpr (by omega)
  have xp := zero_lt_one.trans_le hx
  have e := log_le_log (show (0:ℝ) < (1+x)^n by positivity)
    (upper_expansion hd rfl small)
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,
    log_mul (by norm_num) xp.ne'] at e
  have k := mul_le_mul_of_nonneg_left (log_comparison ha xp) (Nat.cast_nonneg d)
  have hl : (n:ℝ)+1 ≤ 2*(d:ℝ) := by exact_mod_cast h
  have hn := log_le_log (by positivity) hl
  have last : ((n:ℝ)-a*d) * log (1+x) ≤ log (2*(d:ℝ)) := by
    linarith only [e,k,hn]
  rcases le_total (n:ℝ) (a*d) with easy|le
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr easy)
      (log_nonneg (by norm_num))).trans (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n]))
  exact (mul_le_mul_of_nonneg_left
    (log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ) ≤ 1+x))
    (sub_nonneg.mpr le)).trans last

theorem threshold_upper (ha : Rate a) (hd : 0<d) :
    (threshold d:ℝ) ≤ a*d + 1 + log (2*(d:ℝ)) / log 2 := by
  have hl := (threshold_spec d).1
  have hu := (lower_bound d).trans (dimension_bound d)
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show threshold d ≠ 0 by omega)
  have hp : (0:ℝ) < log 2 := log_pos (by norm_num)
  rw [eq,Nat.cast_succ]
  rcases lt_or_ge d n with lt|le
  · have small : G n d < 2^d := by
      by_contra! valid
      have hn : threshold d ≤ n :=
        Nat.find_min' (show ∃ m, d ≤ m ∧ 2^d ≤ G m d from
          ⟨_,leaf_bound (embeds_double d)⟩) ⟨lt.le,valid⟩
      omega
    have b := (le_div_iff₀ hp).mpr (rate_near ha lt (by omega) small)
    linarith only [b]
  · have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have z : (0:ℝ) ≤ log (2*(d:ℝ))/log 2 := div_nonneg (log_nonneg (by linarith)) hp.le
    have b : (n:ℝ) ≤ d := Nat.cast_le.mpr le
    linarith only [b,z,mul_le_mul_of_nonneg_right ha.1.le (Nat.cast_nonneg d)]

theorem error_bound (h : OneExtra) (ha : Rate a) (hd : 0 < d) :
    a ≤ (dimension d:ℝ) / d ∧ (dimension d:ℝ) / d ≤
      a + 3/(d:ℝ) + (log (d:ℝ) / d) / log 2 := by
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hp : (0:ℝ) < log 2 := log_pos (by norm_num)
  have low : (threshold d:ℝ) ≤ dimension d := Nat.cast_le.mpr (lower_bound d)
  have high : (dimension d:ℝ) ≤ (threshold d:ℝ)+1 := by exact_mod_cast h d hd
  have e := threshold_upper ha hd
  rw [log_mul (by norm_num) dp.ne',add_div,div_self hp.ne'] at e
  refine ⟨(le_div_iff₀ dp).mpr ((rate_lower ha _).trans low),?_⟩
  have b : (dimension d:ℝ) ≤ a*d + 3 + log (d:ℝ)/log 2 := by linarith only [high,e]
  apply (div_le_div_of_nonneg_right b dp.le).trans_eq
  rw [add_div,add_div,mul_div_cancel_right₀ _ dp.ne',div_right_comm (log (d:ℝ))]

theorem limit_of_rate (h : OneExtra) (ha : Rate a) :
    Tendsto (fun d : ℕ => (dimension d:ℝ)/d) atTop (𝓝 a) := by
  have r : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have n : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have t : Tendsto (fun d : ℕ =>
      a + 3/(d:ℝ) + (log (d:ℝ) / d) / log 2) atTop (𝓝 a) := by
    simpa [Function.comp_def] using
      ((tendsto_const_nhds (x:=a)).add (n.const_div_atTop 3)).add
        ((r.comp n).div_const (log 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    ((eventually_gt_atTop 0).mono fun d hd => (error_bound h ha hd).1)
    ((eventually_gt_atTop 0).mono fun d hd => (error_bound h ha hd).2)

theorem rate_unique (h : OneExtra) {b : ℝ} (ha : Rate a) (hb : Rate b) : a = b :=
  tendsto_nhds_unique (limit_of_rate h ha) (limit_of_rate h hb)

#print axioms limit_of_rate
end
end MO168099

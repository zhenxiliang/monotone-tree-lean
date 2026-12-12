import TreeAudit.SmallDelta

/-! Uniform terminal prices from n = 375 on. A tangent inequality for
log and the four-term derivative permit any u ≥ 15/n. -/
namespace TreeAudit.SmallHall
open Finset Candidate FlatHall
open LineHall (score)
noncomputable section
variable {n t x g : ℕ} {K u : ℝ}

theorem log_tangent {r : ℝ} (hr : 29/100 ≤ r) :
    Real.log (1+r) ≤ (89/100)*r := by
  have ht : Real.log (5/4) ≤ 9/40 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    calc
      _ ≤ ((9:ℝ)/640+1)^16 := by norm_num
      _ ≤ (Real.exp (9/640))^16 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
      _ = _ := by rw [←Real.exp_nat_mul];congr 1;norm_num
  have hp : 0 < 1+r := by linarith
  have z := Real.log_le_sub_one_of_pos
    (show 0 < (1+r)/(5/4) by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at z
  linarith

theorem log_step (hn : 375 ≤ n) (hg : 229*n ≤ 1000*g) (hx : g ≤ x) (ht : x < n) :
    Real.log (x.choose (g-1):ℝ) - Real.log ((x-1).choose (g-1):ℝ) ≤
      (89/100)*(((g:ℝ)-1)/((x-g+1:ℕ):ℝ)) := by
  have c : (0:ℝ)<x.choose (g-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have d : (0:ℝ)<(x-1).choose (g-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h := Nat.choose_mul_succ_eq (x-1) (g-1)
  rw [show x-1+1=x by omega,show x-(g-1)=x-g+1 by omega] at h
  have e : (x.choose (g-1):ℝ)/((x-1).choose (g-1):ℝ)=(x:ℝ)/((x-g+1:ℕ):ℝ) := by
    rw [div_eq_div_iff d.ne' (by positivity),mul_comm (x:ℝ)]
    exact_mod_cast h.symm
  have ek : (x:ℝ)/((x-g+1:ℕ):ℝ) = 1+((g:ℝ)-1)/((x-g+1:ℕ):ℝ) := by
    rw [one_add_div (by positivity : ((x-g+1:ℕ):ℝ)≠0)]
    congr 1
    rw [Nat.cast_add_one,Nat.cast_sub hx]
    ring
  rw [←Real.log_div c.ne' d.ne',e,ek]
  apply log_tangent
  rw [div_le_div_iff₀ (by norm_num) (by positivity),←Nat.cast_one (R:=ℝ),
      ←Nat.cast_sub (by omega : 1≤g)]
  exact_mod_cast (show 29*(x-g+1) ≤ (g-1)*100 by omega)

theorem slope (hn : 375 ≤ n) (hg : 229*n ≤ 1000*g) (hu : 15/(n:ℝ) ≤ u) :
    (377:ℝ)/1000*n ≤ (g:ℝ)^2/2 * Real.log (1+u) := by
  have hn' : (375:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : 0 < (n:ℝ) := by linarith
  have hc : (229:ℝ)/1000*n ≤ g := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_comm _ (1000:ℝ)]
    exact_mod_cast hg
  have hd := pow_le_pow_left₀ (by positivity) hc 2
  have hl : (144:ℝ)/10/n ≤ Real.log (1+u) := by
    apply le_trans _ (Real.log_le_log (by positivity) (add_le_add (le_refl 1) hu))
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [show 1-(1+15/(n:ℝ))⁻¹ = 15/(n+15:ℝ) by field_simp]
    rw [div_le_div_iff₀ n0 (by positivity)]
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (g:ℝ)^2/2))
  rw [←mul_div_assoc,le_div_iff₀ n0]
  linarith only [hd,sq_nonneg (n:ℝ)]

theorem score_step (hn : 375 ≤ n) (hg : 229*n ≤ 1000*g) (hx : 2*g ≤ x)
    (hxn : x < n) (hu : 15/(n:ℝ) ≤ u) : score g (x+1) u ≤ score g x u := by
  let A := ((x-g+1:ℕ):ℝ)
  have ha : 2 ≤ A := by unfold A;exact_mod_cast (show 2 ≤ x-g+1 by omega)
  have hb : A+4 ≤ 782/1000*n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    unfold A; exact_mod_cast (show (x-g+1+4)*1000 ≤ 782*n by omega)
  have ha' : 0 < A := by linarith
  have am : 89/100*((A+1)*(A+2)) ≤ (186/100)*(377/1000*n)*A := by
    linarith only [mul_le_mul_of_nonneg_right hb ha'.le,ha,sq_nonneg A]
  have g1 : (1:ℝ) ≤ g := by exact_mod_cast (show 1≤g by omega)
  have h1 := log_step hn hg (by omega : g ≤ x) hxn
  have h2 := delta hn hg (by omega : g ≤ x) hxn
  have h3 : 89/100*(((g:ℝ)-1)/A) ≤
      (ratio true x g - ratio true (x+1) g) * ((g:ℝ)^2/2 * Real.log (1+u)) := by
    refine le_trans ?_ (mul_le_mul h2 (slope hn hg hu) (by positivity)
      ((mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr g1) (by positivity))).trans h2))
    change _ ≤ (186/100)*(((g:ℝ)-1)/((A+1)*(A+2))) * (377/1000*n)
    rw [←mul_div_assoc (89/100:ℝ),←mul_div_assoc (186/100:ℝ),
      div_mul_eq_mul_div _ _ ((377:ℝ)/1000*n),div_le_div_iff₀ ha' (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left am (sub_nonneg.mpr g1)]
  unfold score
  rw [Nat.add_sub_cancel]
  unfold A at h3
  linarith only [h3,h1]

theorem score_comp (hn : 375 ≤ n) (hg : 229*n ≤ 1000*g) (hx : 2*g ≤ x)
    (hxn : x ≤ n) (hu : 15/(n:ℝ) ≤ u) : score g n u ≤ score g x u := by
  induction hxn using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ x h ih => exact (ih (by omega)).trans (score_step hn hg hx h hu)

theorem final_count (hn : 375 ≤ n) (hg : 229*n ≤ 1000*(n-t)) :
    (n.choose t:ℝ)/10 ≤ ((n-1).choose (n-t-1):ℝ)/2 := by
  have ht : t ≤ n := by omega
  have step := Nat.succ_mul_choose_eq (n-1) (n-t-1)
  rw [show (n-1).succ=n by omega,show (n-t-1).succ=n-t by omega,
    Nat.choose_symm ht] at step
  have h : n.choose t ≤ 5*(n-1).choose (n-t-1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<n by omega)
    calc
      _ ≤ (5*(n-t))*n.choose t := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [mul_assoc,mul_comm (n-t),← step];ring
  have : (n.choose t:ℝ) ≤ 5*((n-1).choose (n-t-1):ℝ) := by exact_mod_cast h
  linarith

theorem fee (hn : 375 ≤ n) (hg : 229*n ≤ 1000*(n-t))
    (hk1 : 1 ≤ K) (hk : K ≤ (G n (t+1):ℝ) / (n.choose (t+1):ℝ))
    (hu : 15/(n:ℝ) ≤ u) (hx : Eligible n t true x) :
    ((0:ℕ):ℝ)+1 ≤ cutoff true x (n-t) ∧
    (n.choose t:ℝ)/10 * price n t K u ≤ value (n-t) 0 u true x := by
  let g := n-t
  have h2 := LowerHall.eligible_large (by omega : 20 ≤ n-t) hx
  have xg : 2*g ≤ x := h2
  have xn := hx.2.1
  have gt : 2 ≤ g := by unfold g;omega
  have gn : g ≤ n := by omega
  have hm := score_comp hn hg xg xn hu
  have k0 : K ≤ ratio true n g := by
    apply hk.trans
    simpa using leaf_ratio (show 1 ≤ t+1 by omega)
      (by omega : t+1 ≤ n) (Nat.sub_le n (t+1-1)) le_rfl
  have kx : K ≤ ratio true x g := by
    apply hk.trans
    simpa using leaf_ratio (show 1 ≤ t+1 by omega) (by omega : t+1 ≤ n)
      (by simpa using hx.1 : n-(t+1-1) ≤ x) hx.2.1
  have hc := eligible_cutoff (by omega : 2 ≤ n-t) hx
  refine ⟨by simpa using hc,?_⟩
  have ct : (0:ℝ)<n.choose t := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have cn : (0:ℝ)<(n-1).choose (g-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have cx : (0:ℝ)<(x-1).choose (g-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hz : 0 < cutoff true x g := lt_of_lt_of_le zero_lt_one hc
  have hh : 0 < u := lt_of_lt_of_le (by have : 0<n := (by omega);positivity) hu
  have hw : 0 < 1+u := by positivity
  have comp : ((x-1).choose (g-1):ℝ)/2 ≤ cutoff true x g :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left cx.le (hk1.trans kx))
      (by norm_num)
  have c1 := Real.log_le_log (by positivity) (final_count hn hg)
  have c2 := Real.log_le_log (by positivity) comp
  rw [Real.log_div cn.ne' (by norm_num)] at c1
  rw [Real.log_div cx.ne' (by norm_num)] at c2
  have c3 := mul_le_mul_of_nonneg_right k0
    (mul_nonneg (by positivity : 0 ≤ (g:ℝ)^2/2) (Real.log_nonneg (by linarith : 1 ≤ 1+u)))
  unfold value price limit
  simp only [Nat.cast_zero,zero_div,sub_zero,mul_one]
  change (n.choose t:ℝ)/10 * (1+u)^(K*g^2/2-g) ≤
    cutoff true x g * (1+u)^((g:ℝ)^2*ratio true x g/2-g)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hz.ne' (by positivity),
    Real.log_rpow hw,Real.log_rpow hw]
  change score g n u ≤ score g x u at hm
  unfold score at hm
  change Real.log ((n.choose t:ℝ)/10) ≤ Real.log ((n-1).choose (g-1):ℝ) - Real.log 2 at c1
  linarith only [hm,c1,c2,c3]

end
end TreeAudit.SmallHall

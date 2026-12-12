import TreeAudit.LineTerminal
import TreeAudit.LowerHall

/-! A uniform price for a terminal Hall witness. As the supporting ground
set grows, the logarithm of the binomial factor rises more slowly than
the contribution from the tail ratio falls. -/
namespace TreeAudit.LineHall
open Finset Candidate FlatHall
noncomputable section

variable {g n t x : ℕ} {u : ℝ}

theorem near_ratio (hg : 2 ≤ g) (hx : g ≤ x) :
    (x.choose (g-2):ℝ)/(x.choose (g-1):ℝ) =
      ((g:ℝ)-1)/(((x-g+1:ℕ):ℝ)+1) := by
  have h := Nat.choose_succ_right_eq x (g-2)
  rw [show g-2+1=g-1 by omega,show x-(g-2)=x-g+1+1 by omega] at h
  have c : (0:ℝ)<x.choose (g-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [div_eq_div_iff c.ne' (by positivity),mul_comm ((g:ℝ)-1),
      ← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ g)]
  exact_mod_cast h.symm

theorem next_ratio (hg : 3 ≤ g) (hx : g ≤ x) :
    let A := ((x-g+1:ℕ):ℝ)
    (x.choose (g-3):ℝ)/(x.choose (g-1):ℝ) =
      (((g:ℝ)-2)/(A+2)) * (((g:ℝ)-1)/(A+1)) := by
  intro A
  have h1 := near_ratio (by omega : 2 ≤ g) hx
  have h2 := near_ratio (by omega : 2 ≤ g-1) (by omega : g-1 ≤ x)
  rw [show g-1-2=g-3 by omega,show g-1-1=g-2 by omega,
      show x-(g-1)+1=x-g+1+1 by omega,Nat.cast_add_one,
      Nat.cast_sub (by omega : 1≤g),Nat.cast_one,sub_sub,add_assoc,one_add_one_eq_two] at h2
  unfold A
  rw [←h1,←h2,div_mul_div_cancel₀ (by exact_mod_cast (Nat.choose_pos (show g-2≤x by omega)).ne')]

theorem ratio_step (hg : 3 ≤ g) (hx : g ≤ x) (step : x-g+1+3 ≤ 4*(g-2)) :
    let A := ((x-g+1:ℕ):ℝ)
    (3/2)*(((g:ℝ)-1)/((A+1)*(A+2))) ≤ ratio true x g - ratio true (x+1) g := by
  intro A
  have h1 := near_ratio (by omega : 2≤g) hx
  have h2 := near_ratio (by omega : 2≤g) (hx.trans (Nat.le_succ _))
  have h4 := next_ratio hg hx
  have h5 := next_ratio hg (hx.trans (Nat.le_succ _))
  dsimp only at h4 h5
  rw [show x+1-g+1=x-g+1+1 by omega, Nat.cast_add_one,add_assoc,one_add_one_eq_two] at h2
  rw [show x+1-g+1=x-g+1+1 by omega, Nat.cast_add_one,add_assoc,add_assoc,
    show (1:ℝ)+2=3 by norm_num,one_add_one_eq_two] at h5
  have h3 : ∑ k ∈ range (g-3), ((x+1).choose k:ℝ)/((x+1).choose (g-1):ℝ) ≤
      ∑ k ∈ range (g-3), (x.choose k:ℝ)/(x.choose (g-1):ℝ) := by
    apply sum_le_sum
    intro k hk
    exact FlatHall.ratio_step (by have := mem_range.mp hk;omega) (by omega)
  have eq (y : ℕ) (hy : g ≤ y) :
      ratio true y g = (∑ k ∈ range (g-3), (y.choose k:ℝ)/(y.choose (g-1):ℝ)) +
        (y.choose (g-3):ℝ)/(y.choose (g-1):ℝ) + (y.choose (g-2):ℝ)/(y.choose (g-1):ℝ) + 1 := by
    have den : (0:ℝ)<y.choose (g-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    unfold ratio numerator denominator
    rw [if_pos rfl,Nat.cast_sum]
    simp only [div_eq_mul_inv,sum_mul]
    nth_rw 1 [show g=g-3+1+1+1 by omega]
    rw [sum_range_succ,sum_range_succ,sum_range_succ,show g-3+1+1=g-1 by omega,
      show g-3+1=g-2 by omega,mul_inv_cancel₀ den.ne']
  rw [eq x hx,eq (x+1) (by omega),h1,h2,h4,h5]
  let Z := ((g:ℝ)-1)/((A+1)*(A+2))
  have p : 0 ≤ A := Nat.cast_nonneg _
  have e : Z = ((g:ℝ)-1)/(A+1) - ((g:ℝ)-1)/(A+2) := by
    unfold Z;field_simp;ring
  have e2 : Z * (2*((g:ℝ)-2)/(A+3)) =
      (((g:ℝ)-2)/(A+2)) * (((g:ℝ)-1)/(A+1)) - (((g:ℝ)-2)/(A+3)) * (((g:ℝ)-1)/(A+2)) := by
    unfold Z;field_simp;ring
  have le : (1:ℝ)/2 ≤ 2*((g:ℝ)-2)/(A+3) := by
    have aux : A+3 ≤ 4*((g:ℝ)-2) := by
      rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_sub (by omega : 2 ≤ g)]
      unfold A;exact_mod_cast step
    rw [le_div_iff₀ (by positivity)];linarith
  have z0 : 0 ≤ Z := div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1≤g by omega))) (by positivity)
  have gain := mul_le_mul_of_nonneg_left le z0
  unfold Z at gain e e2
  unfold A at gain e e2 ⊢
  linarith only [h3,e,e2,gain]

theorem log_step (hg : 2 ≤ g) (hx : g ≤ x) :
    Real.log (x.choose (g-1):ℝ) - Real.log ((x-1).choose (g-1):ℝ) ≤
      ((g:ℝ)-1)/((x-g+1:ℕ):ℝ) := by
  have c : (0:ℝ)<x.choose (g-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have d : (0:ℝ)<(x-1).choose (g-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h := Nat.choose_mul_succ_eq (x-1) (g-1)
  rw [show x-1+1=x by omega,show x-(g-1)=x-g+1 by omega] at h
  have e : (x.choose (g-1):ℝ)/((x-1).choose (g-1):ℝ)=(x:ℝ)/((x-g+1:ℕ):ℝ) := by
    rw [div_eq_div_iff d.ne' (by positivity),mul_comm (x:ℝ)]
    exact_mod_cast h.symm
  rw [← Real.log_div c.ne' d.ne',e]
  have x0 : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one (by positivity : ((x-g+1:ℕ):ℝ)≠0)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.cast_add_one,Nat.cast_sub hx]
  linarith

def score (g x : ℕ) (u : ℝ) :=
  Real.log ((x-1).choose (g-1):ℝ) + ratio true x g * ((g:ℝ)^2/2 * Real.log (1+u))

theorem score_step (hn : 650 ≤ n) (hg : 229*n ≤ 1000*g) (hx : 2*g ≤ x)
    (hxn : x < n) : score g (x+1) (21/n) ≤ score g x (21/n) := by
  let A := ((x-g+1:ℕ):ℝ)
  have hn' : (650:ℝ) ≤ n := by exact_mod_cast hn
  have n0 : 0 < (n:ℝ) := by linarith
  have ha : 2 ≤ A := by unfold A; exact_mod_cast (show 2 ≤ x-g+1 by omega)
  have hb : A+4 ≤ 78/100*n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    unfold A; exact_mod_cast (show (x-g+1+4)*100 ≤ 78*n by omega)
  have hc : (229:ℝ)/1000*n ≤ g := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_comm _ (1000:ℝ)]
    exact_mod_cast hg
  have hd := pow_le_pow_left₀ (by positivity) hc 2
  have hl : (52:ℝ)/100*n ≤ (g:ℝ)^2/2 * Real.log (1+21/n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (LineTerminal.log_leaf hn')
      (by positivity : 0 ≤ (g:ℝ)^2/2))
    rw [← mul_div_assoc,le_div_iff₀ n0]
    linarith only [hd,sq_nonneg (n:ℝ)]
  have ha' : 0 < A := by linarith
  have am : (A+1)*(A+2) ≤ 78/100*n*A := by
    linarith only [mul_le_mul_of_nonneg_right hb ha'.le, ha]
  have g2 : 2 ≤ g := by omega
  have g1 : (1:ℝ) ≤ g := by exact_mod_cast (show 1≤g by omega)
  have h1 := log_step g2 (by omega : g ≤ x)
  have h2 := ratio_step (by omega : 3 ≤ g) (by omega : g ≤ x) (by omega)
  have h3 : ((g:ℝ)-1)/A ≤
      (ratio true x g - ratio true (x+1) g) * ((g:ℝ)^2/2 * Real.log (1+21/n)) := by
    refine le_trans ?_ (mul_le_mul h2 hl (by positivity)
      ((mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr g1) (by positivity))).trans h2))
    change _ ≤ (3/2)*(((g:ℝ)-1)/((A+1)*(A+2))) * (52/100*n)
    rw [mul_comm (3/2:ℝ),mul_assoc,show (3:ℝ)/2*(52/100*n)=78/100*n by ring]
    rw [div_mul_eq_mul_div,div_le_div_iff₀ ha' (by positivity)]
    exact (mul_le_mul_of_nonneg_left am (sub_nonneg.mpr g1)).trans (by ring_nf;exact le_rfl)
  unfold score
  rw [Nat.add_sub_cancel]
  unfold A at h3
  linarith only [h3,h1]

theorem score_comp (hn : 650 ≤ n) (hg : 229*n ≤ 1000*g) (hx : 2*g ≤ x)
    (hxn : x ≤ n) : score g n (21/n) ≤ score g x (21/n) := by
  induction hxn using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ x h ih => exact (ih (by omega)).trans (score_step hn hg hx h)

theorem final_count (hn : 650 ≤ n) (hg : 229*n ≤ 1000*(n-t)) :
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

theorem fee (hn : 650 ≤ n) (hg : 229*n ≤ 1000*(n-t))
    (hk : 1422/1000 ≤ (G n (t+1):ℝ) / (n.choose (t+1):ℝ))
    (hx : Eligible n t true x) :
    ((0:ℕ):ℝ)+1 ≤ cutoff true x (n-t) ∧
    (n.choose t:ℝ)/10 * price n t (1422/1000) (21/n) ≤ value (n-t) 0 (21/n) true x := by
  let g := n-t
  let u := (21:ℝ)/n
  have h2 := LowerHall.eligible_large (by omega : 20 ≤ n-t) hx
  have xg : 2*g ≤ x := h2
  have xn := hx.2.1
  have gt : 2 ≤ g := by unfold g;omega
  have gn : g ≤ n := by omega
  have hm := score_comp hn hg xg xn
  have k0 : 1422/1000 ≤ ratio true n g := by
    apply hk.trans
    simpa using leaf_ratio (show 1 ≤ t+1 by omega)
      (by omega : t+1 ≤ n) (Nat.sub_le n (t+1-1)) le_rfl
  have kx : 1422/1000 ≤ ratio true x g := by
    apply hk.trans
    simpa using leaf_ratio (show 1 ≤ t+1 by omega) (by omega : t+1 ≤ n)
      (by simpa using hx.1 : n-(t+1-1) ≤ x) hx.2.1
  have hc := eligible_cutoff (by omega : 2 ≤ n-t) hx
  refine ⟨by simpa using hc,?_⟩
  have ct : (0:ℝ)<n.choose t := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have cn : (0:ℝ)<(n-1).choose (g-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have cx : (0:ℝ)<(x-1).choose (g-1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hz : 0 < cutoff true x g := lt_of_lt_of_le zero_lt_one hc
  have hh : 0 < u := by unfold u;have : 0<n := (by omega);positivity
  have hw : 0 < 1+u := by positivity
  have comp : ((x-1).choose (g-1):ℝ)/2 ≤ cutoff true x g :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left cx.le (by linarith : 1 ≤ ratio true x g))
      (by norm_num)
  have c1 := Real.log_le_log (by positivity) (final_count hn hg)
  have c2 := Real.log_le_log (by positivity) comp
  rw [Real.log_div cn.ne' (by norm_num)] at c1
  rw [Real.log_div cx.ne' (by norm_num)] at c2
  have c3 := mul_le_mul_of_nonneg_right k0
    (mul_nonneg (by positivity : 0 ≤ (g:ℝ)^2/2) (Real.log_nonneg (by linarith : 1 ≤ 1+u)))
  unfold value price limit
  simp only [Nat.cast_zero,zero_div,sub_zero,mul_one]
  change (n.choose t:ℝ)/10 * (1+u)^((1422:ℝ)/1000*g^2/2-g) ≤
    cutoff true x g * (1+u)^((g:ℝ)^2*ratio true x g/2-g)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hz.ne' (by positivity),
    Real.log_rpow hw,Real.log_rpow hw]
  change score g n u ≤ score g x u at hm
  unfold score at hm
  change Real.log ((n.choose t:ℝ)/10) ≤ Real.log ((n-1).choose (g-1):ℝ) - Real.log 2 at c1
  linarith only [hm,c1,c2,c3]

end
end TreeAudit.LineHall

import TreeAudit.PowerScore

/-! A sharper smoothing estimate. Uniformly removing one of a+1 test
coordinates gives a two-term recurrence for the hypergeometric score.
It makes a smoothing length of order n/j sufficient in the middle band. -/
namespace TreeAudit.MiddleScore
open TreeAudit.Prefix TreeAudit.Swap Finset
noncomputable section
variable {n i a d j L : ℕ}

def term (u v L a k : ℕ) : ℝ :=
  (u.choose k:ℝ)*(v.choose (a-k):ℝ)*coeff L k

theorem choose_step (u k : ℕ) :
    (u.choose (k+1):ℝ)*((k:ℝ)+1) = (u.choose k:ℝ)*((u:ℝ)-k) := by
  by_cases h : k ≤ u
  · rw [← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq u k
  · rw [Nat.choose_eq_zero_of_lt (by omega : u < k+1),
      Nat.choose_eq_zero_of_lt (by omega : u < k)]
    simp

theorem left_step (u v L a k : ℕ) :
    ((k:ℝ)+1) * ((u.choose (k+1):ℝ)*(v.choose (a+1-(k+1)):ℝ)*coeff L k) =
      ((u:ℝ)-k)*term u v L a k := by
  rw [Nat.succ_sub_succ_eq_sub,term]
  have hh := congrArg (fun r : ℝ => r * (v.choose (a-k):ℝ)*coeff L k) (choose_step u k)
  dsimp only at hh
  linarith only [hh]

theorem right_step (u v L a k : ℕ) (hk : k ≤ a) :
    ((a:ℝ)+1-k) * term u v L (a+1) k =
      ((v:ℝ)-a+k)*term u v L a k := by
  have hh := congrArg (fun r : ℝ => r * (u.choose k:ℝ)*coeff L k) (choose_step v (a-k))
  dsimp only at hh
  rw [Nat.cast_sub hk] at hh
  unfold term
  rw [show a+1-k=a-k+1 by omega]
  linarith only [hh]

theorem mass_step (u v L a : ℕ) :
    ((L:ℝ)+a+1) * ∑ k ∈ range (a+1+1), term u v L (a+1) k =
      L*(v.choose (a+1):ℝ) +
      ((u:ℝ)+v-a) * ∑ k ∈ range (a+1), term u v L a k := by
  let Z := term u v L (a+1)
  have coef (k : ℕ) :
      ((L:ℝ)+(k:ℝ)+1)*Z (k+1) = ((u:ℝ)-k)*term u v L a k := by
    refine Eq.trans ?_ (left_step u v L a k)
    unfold Z term
    have e := coeff_step L k
    rw [Nat.cast_add_one] at e
    have hh := congrArg (fun r : ℝ =>
      r*(u.choose (k+1):ℝ)*(v.choose (a+1-(k+1)):ℝ)) e
    dsimp only at hh
    linarith only [hh]
  have one : ∑ k ∈ range (a+1+1), ((L:ℝ)+k)*Z k =
      L*(v.choose (a+1):ℝ) + ∑ k ∈ range (a+1), ((u:ℝ)-k)*term u v L a k := by
    rw [sum_range_succ',add_comm]
    simp only [Nat.cast_add_one,Nat.cast_zero,add_zero,← add_assoc,coef]
    simp [Z,term,coeff]
  have two : ∑ k ∈ range (a+1+1), ((a:ℝ)+1-k)*Z k =
      ∑ k ∈ range (a+1), ((v:ℝ)-a+k)*term u v L a k := by
    rw [sum_range_succ,Nat.cast_add_one,sub_self,zero_mul,add_zero]
    exact sum_congr rfl fun k hk => right_step u v L a k (Nat.le_of_lt_succ (mem_range.mp hk))
  calc
    _ = (∑ k ∈ range (a+1+1), ((L:ℝ)+k)*Z k) +
        ∑ k ∈ range (a+1+1), ((a:ℝ)+1-k)*Z k := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      unfold Z;ring
    _ = _ := by
      rw [one,two,add_assoc,← sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro k _
      ring

theorem score_step (hid : i ≤ d) (hdn : d ≤ n) (ha : a+1 ≤ n-i) (L : ℕ) :
    ((L:ℝ)+a+1) * score n d i L (a+1) =
      L*((d-i).choose (a+1):ℝ)/((n-i).choose (a+1):ℝ) +
      ((a:ℝ)+1)*score n d i L a := by
  have h0 : 0 < ((n-i).choose a:ℝ) := by exact_mod_cast Nat.choose_pos (show a ≤ n-i by omega)
  have h1 : 0 < ((n-i).choose (a+1):ℝ) := by exact_mod_cast Nat.choose_pos ha
  have step := mass_step (n-d) (d-i) L a
  rw [← Nat.cast_add (n-d) (d-i),show n-d+(d-i)=n-i by omega] at step
  change ((L:ℝ)+a+1)*((∑ k ∈ range (a+1+1), term (n-d) (d-i) L (a+1) k)/_) =
    _+((a:ℝ)+1)*((∑ k ∈ range (a+1), term (n-d) (d-i) L a k)/_)
  rw [← mul_div_assoc,step,add_div,add_right_inj]
  have eq := choose_step (n-i) a
  rw [← mul_div_assoc,div_eq_div_iff h1.ne' h0.ne']
  rw [mul_right_comm _ _ ((n-i).choose a:ℝ),mul_comm _ ((n-i).choose a:ℝ),← eq]
  ring


theorem hypergeometric {u v a : ℕ} (huv : u ≤ v) (ha : a ≤ v) :
    (u.choose a : ℝ) / (v.choose a : ℝ) ≤ ((u:ℝ)/v)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hc : (0:ℝ)<(v.choose a:ℝ) := by exact_mod_cast Nat.choose_pos (show a ≤ v by omega)
    have hv : (0:ℝ) < v := by exact_mod_cast (show 0 < v by omega)
    have hm : (0:ℝ) < (v:ℝ)-a := by
      apply sub_pos.mpr
      exact_mod_cast (show a < v from ha)
    have ha' : (0:ℝ) < (v.choose (a+1):ℝ) := by exact_mod_cast Nat.choose_pos ha
    have h : ((u:ℝ)-a)/((v:ℝ)-a) ≤ (u:ℝ)/v := by
      apply (div_le_div_iff₀ hm hv).mpr
      have hlt : (u:ℝ) ≤ v := by exact_mod_cast huv
      linarith only [mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg a)]
    have step : ((u.choose (a+1):ℝ) / (v.choose (a+1):ℝ)) =
        ((u:ℝ)-a)/((v:ℝ)-a) * ((u.choose a:ℝ)/(v.choose a:ℝ)) := by
      rw [div_mul_div_comm,div_eq_div_iff ha'.ne' (mul_pos hm hc).ne',
        mul_comm _ (v.choose a : ℝ),mul_comm _ (u.choose a:ℝ),← choose_step,← choose_step]
      ring
    rw [step,pow_succ']
    exact mul_le_mul h (ih (by omega)) (by positivity) (by positivity)

theorem geom_pay {p y : ℝ} (h0 : 0 < p) (_hp : p ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (a L : ℕ)
    (pay : (1-p)*(1+((a:ℝ)+1)*y) ≤ (L:ℝ)*y*p) :
    L*(p*(1-y))^(a+1) + ((a:ℝ)+1)*p^a ≤
      ((L:ℝ)+a+1)*p^(a+1) := by
  have hf : (1-y)^(a+1)*(1+((a:ℝ)+1)*y) ≤ 1 := by
    have e := one_add_mul_le_pow (by linarith : -2 ≤ y) (a+1)
    rw [Nat.cast_add_one] at e
    refine (mul_le_mul_of_nonneg_left e (pow_nonneg (sub_nonneg.mpr hy') _)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hy') (by linarith))
      (by nlinarith [sq_nonneg y])
  have up := mul_le_mul_of_nonneg_left hf (show (0:ℝ) ≤ L*p^(a+1) by positivity)
  have cp := mul_le_mul_of_nonneg_left pay (show (0:ℝ) ≤ ((a:ℝ)+1)*p^a by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+((a:ℝ)+1)*y)
  rw [mul_pow,pow_succ p]
  rw [pow_succ p] at up
  linarith only [up,cp]

theorem score_le {p y : ℝ} (h0 : 0 < p) (hp : p ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (hid : i ≤ d) (hdn : d < n)
    (nu : ((d-i:ℕ):ℝ)/((n-i:ℕ):ℝ) ≤ p*(1-y))
    (pay : (1-p)*(1+(j:ℝ)*y) ≤ (L:ℝ)*y*p) (ha : a ≤ j) :
    score n d i L a ≤ p^a := by
  induction a with
  | zero => simp [score,coeff]
  | succ a ih =>
    by_cases hh : a+1 ≤ n-i
    · have hq : 0 < (L:ℝ)+a+1 := by positivity
      apply le_of_mul_le_mul_left _ hq
      rw [score_step hid hdn.le hh]
      have hgeom := (hypergeometric (Nat.sub_le_sub_right hdn.le i) hh).trans
        (pow_le_pow_left₀ (by positivity) nu _)
      rw [mul_div_assoc]
      apply (add_le_add (mul_le_mul_of_nonneg_left hgeom (by positivity))
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))).trans
      apply geom_pay h0 hp hy hy'
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hp)) pay
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hy)
    · unfold score
      rw [Nat.choose_eq_zero_of_lt (by omega : n-i < a+1),Nat.cast_zero,div_zero]
      positivity


theorem envelope (hj : 0 < j) (hji : j ≤ i) (hid : i ≤ d) (hdn : d < n)
    (hL : (n:ℝ)-j+(j:ℝ)^2*((1-(d:ℝ)/n)/((d:ℝ)/n)) ≤ (L:ℝ)*j)
    (ha : a ≤ j) :
    score n d i L a ≤ ((d:ℝ)/n)^a := by
  let p := (d:ℝ)/n
  have j0 : (0:ℝ)<j := by exact_mod_cast hj
  have ji : (j:ℝ) ≤ i := by exact_mod_cast hji
  have idd : (i:ℝ) ≤ d := by exact_mod_cast hid
  have dn : (d:ℝ)<n := by exact_mod_cast hdn
  have n0 : (0:ℝ)<n := by linarith
  have p0 : 0 < p := div_pos (by linarith) n0
  have p1 : p < 1 := (div_lt_one n0).mpr dn
  have nj : 0 < (n:ℝ)-j := by linarith
  have ni : 0 < (n:ℝ)-i := by linarith
  let c := (1-p)/p
  let y := c*j/((n:ℝ)-j)
  have c0 : 0 < c := div_pos (sub_pos.mpr p1) p0
  have y0 : 0 ≤ y := by unfold y; positivity
  have pc : p*c=1-p := mul_div_cancel₀ _ p0.ne'
  have pe : p*n=d := div_mul_cancel₀ _ n0.ne'
  have ye : y*((n:ℝ)-j) = c*j := div_mul_cancel₀ _ nj.ne'
  have expr : p*(1-y) = ((d:ℝ)-j)/((n:ℝ)-j) := by
    apply (eq_div_iff nj.ne').mpr
    have h1 := congrArg (fun a : ℝ => p*a) ye
    have h2 := congrArg (fun a : ℝ => a*j) pc
    dsimp only at h1 h2
    linarith only [h1,h2,pe]
  have y1 : y ≤ 1 := by
    have pos : 0 ≤ p*(1-y) := by rw [expr]; exact div_nonneg (by linarith) nj.le
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right pos p0)
  refine score_le p0 p1.le y0 y1 hid hdn ?_ ?_ ha
  · rw [expr,Nat.cast_sub hid,Nat.cast_sub (hid.trans hdn.le)]
    apply (div_le_div_iff₀ ni nj).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr ji) (sub_nonneg.mpr dn.le)]
  · change (n:ℝ)-j+(j:ℝ)^2*c ≤ (L:ℝ)*j at hL
    have aux : 1+(j:ℝ)*y ≤ L*j/((n:ℝ)-j) := by
      apply (le_div_iff₀ nj).mpr
      have h1 := congrArg (fun z : ℝ => (j:ℝ)*z) ye
      dsimp only at h1
      linarith only [h1,hL]
    refine (mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr p1.le)).trans ?_
    have d0 : (0:ℝ)<d := by linarith
    unfold y c p;exact le_of_eq (by field_simp;ring)

def smooth (n : ℕ) := 29*n/1000

theorem actual (hn : 2450 ≤ n) (hp : 77*n ≤ 100*d) (hi : 42 ≤ i)
    (hid : i ≤ d) (hdn : d < n) (ha : a ≤ 42) :
    score n d i (smooth n) a ≤ ((d:ℝ)/n)^a := by
  apply envelope (by decide : 0<42) hi hid hdn _ ha
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hdp : 77/100 ≤ (d:ℝ)/n := by
    rw [div_le_div_iff₀ (by norm_num) hn0,mul_comm (d:ℝ) 100]
    exact_mod_cast hp
  have hc : (1-(d:ℝ)/n)/((d:ℝ)/n) ≤ (3:ℝ)/10 := by
    apply (div_le_iff₀ (by linarith)).mpr;linarith
  have hh : 10*(n:ℝ)+4872 ≤ 420*(smooth n:ℝ) := by
    exact_mod_cast (show 10*n+4872 ≤ 420*smooth n by unfold smooth;omega)
  push_cast;linarith only [hh,hc]

end
end TreeAudit.MiddleScore

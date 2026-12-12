import TreeAudit.LineLogarithms

/-! C7. Real upper bounds for the initial potential per level, using
the exact number of columns or groups. -/
namespace TreeAudit.LineBudgets
open TreeAudit.LineTerminal TreeAudit.LineLogarithms
open Finset
noncomputable section
variable {n k t l : ℕ}

/-- An elementary substitute for the binary-entropy bound. -/
theorem log_choose (hk : k ≤ n) :
    Real.log (n.choose k : ℝ) ≤ 2563/10000*k + 14875/10000*((n:ℝ)-k) := by
  have h : (774/1000:ℝ)^k * (226/1000:ℝ)^(n-k) * (n.choose k : ℝ) ≤ 1 := by
    have hs := single_le_sum (s:=range (n+1))
      (f:=fun i => (774/1000:ℝ)^i * (226/1000:ℝ)^(n-i) * (n.choose i:ℝ))
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [← add_pow,show (774:ℝ)/1000+226/1000=1 by norm_num, one_pow] at hs
    exact hs
  have hp : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) hp.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_one] at hlog
  have h1 := log_early_high
  have h2 := log_early_low
  rw [show (1000:ℝ)/774=(774/1000:ℝ)⁻¹ by norm_num,Real.log_inv] at h1
  rw [show (1000:ℝ)/226=(226/1000:ℝ)⁻¹ by norm_num,Real.log_inv] at h2
  have hu := mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg k)
  have hv := mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg (n-k))
  rw [Nat.cast_sub hk] at hv hlog
  linarith only [hu,hv,hlog]

theorem early {V R : ℝ} (hn : 650 ≤ n) (ht : 1000*(t+1) ≤ 771*n)
    (hv : V ≤ 514/100000) (hr : R ≤ (n:ℝ)/8000000) :
    0 < 1/(350:ℝ)-V/2 ∧
    12/1000*(n:ℝ) <
      ((n:ℝ)-t)/(2*(120/100))*Real.log 351 - R/(1/350-V/2) -
        Real.log (n.choose (t+1):ℝ) := by
  have hn' : 650 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht' : 1000*((t:ℝ)+1) ≤ 771*n := by exact_mod_cast ht
  have above : 1/(4000:ℝ) ≤ 1/350-V/2 := by linarith
  have pos : 0 < 1/(350:ℝ)-V/2 := by linarith
  have price := log_choose (n:=n) (k:=t+1) (by omega)
  rw [Nat.cast_add_one] at price
  have hh : R/(1/350-V/2) ≤ (n:ℝ)/8000000*4000 := by
    apply (div_le_iff₀ pos).mpr
    have v := mul_le_mul_of_nonneg_left above (Nat.cast_nonneg n)
    linarith only [v,hr]
  have l := mul_lt_mul_of_pos_left log_351 (show 0 < (n:ℝ)-t by linarith)
  rw [show (2:ℝ)*(120/100)=240/100 by norm_num,div_div_eq_mul_div]
  exact ⟨pos,by linarith only [hh,price,l,ht',hn']⟩

def H : ℝ := 120/100
def z : ℝ := 229/1000
def gamma : ℝ := 1119/1000
def vv (l q : ℝ) := gamma*l*(217/10000+24/1000*q)
def rr (l q : ℝ) := gamma*l*(924/10000)*(if l=14 then 164/1000 else q)
def ground (l : ℝ) := l*((z-(l-1)*H/650)/2-H/650)
def charge (l : ℝ) := 56/100+8/1000*l

structure Row (l U q : ℝ) : Prop where
  qpos : 0 ≤ q
  threshold : 0 ≤ ground l
  denom : 0 < 1/U-vv l q/2
  margin : 12/1000 < ground l/H * Real.log (1+U*H) - rr l q / (1/U-vv l q/2) - charge l

theorem cost (ht0 : 755*n ≤ 1000*t) (hn : 650 ≤ n) (ht : t ≤ n) (hl : l ≤ n-t) :
    Real.log ((n.choose t:ℝ)*((n-t).choose l : ℝ)) ≤ charge l*n := by
  have ht' : 0 < (n.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hl' : 0 < ((n-t).choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have hn' : (650:ℝ) ≤ n := by exact_mod_cast hn
  have a := log_choose ht
  have d : (755:ℝ)*n ≤ 1000*t := by exact_mod_cast ht0
  have b2 : ((n-t).choose l:ℝ) ≤ ((n:ℝ)/4)^l := by
    have h : ((n-t:ℕ):ℝ) ≤ n/4 := by
      rw [Nat.cast_sub ht];linarith only [d,hn']
    exact (Nat.cast_le.mpr (Nat.choose_le_pow (n-t) l)).trans
      (by rw [Nat.cast_pow];exact pow_le_pow_left₀ (by positivity) h _ )
  have b := Real.log_le_log hl' b2
  rw [Real.log_pow] at b
  rw [Real.log_mul ht'.ne' hl'.ne']
  have c := mul_le_mul_of_nonneg_left (log_small hn').le (Nat.cast_nonneg l)
  unfold charge
  linarith only [a,b,c,d,hn']

theorem row3 : Row 3 19 ((174/1000)^3) := by
  constructor
  · norm_num
  · norm_num [ground,H,z]
  · norm_num [vv,gamma]
  · unfold ground H z rr vv gamma charge
    split <;> first | linarith only [log_g3] | norm_num at *

theorem row4 : Row 4 5 ((174/1000)^2) := by
  constructor
  · norm_num
  · norm_num [ground,H,z]
  · norm_num [vv,gamma]
  · unfold ground H z rr vv gamma charge
    split <;> first | linarith only [log_g4] | norm_num at *

theorem row14 : Row 14 (15/10) (174/1000) := by
  constructor
  · norm_num
  · norm_num [ground,H,z]
  · norm_num [vv,gamma]
  · unfold ground H z rr vv gamma charge
    split <;> first | linarith only [log_g14] | norm_num at *


def B (n t l : ℕ) := (l:ℝ) * (((n:ℝ)-t-((l:ℝ)-1)*H)/2-H)

theorem B_lower (hn : 650 ≤ n) (hg : z*n ≤ (n:ℝ)-t) (hl : 1 ≤ l) :
    ground l*n ≤ B n t l := by
  have hn' : (650:ℝ) ≤ n := by exact_mod_cast hn
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have x := mul_le_mul_of_nonneg_left hn' (sub_nonneg.mpr hl')
  unfold B ground
  rw [mul_assoc (l:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold H
  linarith only [x,hn',hg]

theorem grouped {U q V R : ℝ} (ht0 : 755*n ≤ 1000*t)
    (hn : 650 ≤ n) (ht : t ≤ n) (hg : z*n ≤ (n:ℝ)-t)
    (hl : 1 ≤ l) (hs : l ≤ n-t) (hu : 0 ≤ U) (h : Row l U q)
    (hv : V ≤ vv l q) (hr : R ≤ rr l q*n) :
    0 < 1/U-V/2 ∧
    12/1000*(n:ℝ) < B n t l/H * Real.log (1+U*H) - R/(1/U-V/2) -
      Real.log ((n.choose t:ℝ)*((n-t).choose l:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ctr := cost ht0 hn ht hs
  have base := B_lower hn hg hl
  have hp : 0 < H := by norm_num [H]
  have x : 0 ≤ Real.log (1+U*H) :=
    Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hu hp.le))
  have lower := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right base hp.le) x
  have inv : 1/U-vv l q/2 ≤ 1/U-V/2 := by linarith only [hv]
  have r0 : 0 ≤ rr l q*n := by
    have q0 := h.qpos
    unfold rr gamma
    split <;> positivity
  have upper := div_le_div₀ r0 hr h.denom inv
  have pos := mul_lt_mul_of_pos_right h.margin hn'
  refine ⟨h.denom.trans_le inv,?_⟩
  rw [mul_div_right_comm (rr l q)] at upper
  rw [mul_div_right_comm (ground l),mul_right_comm _ (n:ℝ)] at lower
  linarith only [pos,lower,upper,ctr]

/-- The combined union bound. A terminal margin n/100 also suffices for
the weaker common late threshold 0.01 n used here. -/
theorem total {x : ℝ} (hx : 650 ≤ x) :
    x * Real.exp (-(12/1000)*x) + 10 * Real.exp (-(12/1000)*x) < 1 := by
  have xp : 0 < x := by linarith
  have early : x * Real.exp (-(12/1000)*x) < 1/2 := by
    have a : Real.log x + (-(12/1000))*x < -Real.log 2 := by
      linarith only [log_large hx,hx,log_two]
    have e := Real.exp_lt_exp.mpr a
    rw [Real.exp_add,Real.exp_log xp,Real.exp_neg,
      Real.exp_log (by norm_num : (0:ℝ)<2)] at e
    rwa [one_div]
  have late : 10 * Real.exp (-(12/1000)*x) ≤ x * Real.exp (-(12/1000)*x) := by
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le xp.le
  linarith only [early,late]

end
end TreeAudit.LineBudgets

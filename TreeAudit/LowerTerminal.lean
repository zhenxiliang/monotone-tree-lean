import TreeAudit.LowerEndpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A final-layer variant of C7. Use every immediate successor in the
off-center test, with terminal slope 60/n, and transfer to the full
jump tail. The budget here is per candidate center. -/
namespace TreeAudit.LowerTerminal
open TreeAudit.LowerAsymptotic
noncomputable section

theorem log_two : Real.log 2 < 7/10 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)).mpr
  calc
    _ < ((7:ℝ)/400+1)^40 := by norm_num
    _ ≤ (Real.exp (7/400))^40 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul];congr 1;norm_num

theorem log_leaf {n : ℝ} (hn : 1300 ≤ n) :
    (573/10)/n ≤ Real.log (1+60/n) := by
  have n0 : 0 < n := by linarith
  have np : 0 < 1+60/n := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos np)
  rw [← one_div]
  have e : 1/(1+60/n) = n/(n+60) := by field_simp
  rw [e]
  have eq : 1-n/(n+60)=60/(n+60) := by field_simp
  rw [eq]
  apply (div_le_div_iff₀ n0 (by positivity)).mpr
  linarith

theorem bounds_g {d : ℕ} (hd : 1010 ≤ d) :
    let n := threshold d+1
    let g := n-(d-1)
    (226:ℝ)/1000*n ≤ g ∧ (g:ℝ) ≤ (233:ℝ)/1000*n := by
  obtain ⟨h1,h2,h3,_,_⟩ := bounds hd
  have hn := (threshold_spec d).1
  have h : 226*(threshold d+1) ≤ 1000*(threshold d+1-(d-1)) ∧
      1000*(threshold d+1-(d-1)) ≤ 233*(threshold d+1) := by omega
  dsimp
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_comm _ (1000:ℝ)]
    exact_mod_cast h.1
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_comm _ (1000:ℝ)]
    exact_mod_cast h.2

/-- If V and R are the path-maximum sum and total initial mass, then
the all-neighbors threshold yields a margin exceeding n/100 after the Hall cutoff discount. -/
theorem all_neighbors {n g V R : ℝ} (hn : 1300 ≤ n)
    (hg : 226/1000*n ≤ g) (hg' : g ≤ 233/1000*n)
    (hv : V ≤ 1132/1000*g*(138/10000))
    (hr : R ≤ 1132/1000*g*(943/10000)*n/(1-(38/1000))) :
    let B := (14:ℝ)/10*g^2/2-g
    let U := 60/n
    0 < B ∧ 0 < 1/U-V/2 ∧
      n/100 < B * Real.log (1+U) - R/(1/U-V/2) - 27/100*n := by
  have n0 : 0 < n := by linarith
  have g0 : 0 < g := by linarith
  have sq := mul_self_le_mul_self (show 0 ≤ 226/1000*n by positivity) hg
  have bn := mul_le_mul_of_nonneg_right hn n0.le
  have b : (355:ℝ)/10000 * n^2 ≤ 14/10*g^2/2-g := by linarith only [sq,bn,hg',n0]
  have bp : 0 < (14:ℝ)/10*g^2/2-g := lt_of_lt_of_le (by positivity) b
  have v : V ≤ (364:ℝ)/100000*n := by linarith only [hv,hg',n0]
  have r : R ≤ (2586:ℝ)/100000*n^2 := by
    rw [show (1:ℝ)-(38/1000) = 962/1000 by norm_num] at hr
    linarith only [hr,mul_le_mul_of_nonneg_right hg' n0.le,sq_nonneg n]
  have div : 1/(60/n) = n/60 := by field_simp
  have a : n/(674/10) ≤ 1/(60/n)-V/2 := by rw [div];linarith only [v,n0]
  have ap : 0 < 1/(60/n)-V/2 := lt_of_lt_of_le (by positivity) a
  have upper : R/(1/(60/n)-V/2) ≤ (674/10)*(2586/100000)*n := by
    apply (div_le_iff₀ ap).mpr
    linarith only [r,mul_le_mul_of_nonneg_left a n0.le]
  have lower : 355/10000*(573/10)*n ≤ (14/10*g^2/2-g)*Real.log (1+60/n) := by
    calc
      _ = 355/10000*n^2*((573/10)/n) := by field_simp; ring
      _ ≤ _ := mul_le_mul b (log_leaf hn) (by positivity) bp.le
  exact ⟨bp,ap,by linarith only [upper,lower,n0]⟩

end
end TreeAudit.LowerTerminal

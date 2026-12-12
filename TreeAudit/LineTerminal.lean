import TreeAudit.LineEndpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A final-layer variant of C7. Use every immediate successor in the
off-center test, with terminal slope 21/n, and transfer to the full
jump tail. The budget here is per candidate center. -/
namespace TreeAudit.LineTerminal
open TreeAudit.LineAsymptotic
noncomputable section

theorem log_two : Real.log 2 < 7/10 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)).mpr
  calc
    _ < ((7:ℝ)/400+1)^40 := by norm_num
    _ ≤ (Real.exp (7/400))^40 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul];congr 1;norm_num

theorem log_leaf {n : ℝ} (hn : 650 ≤ n) :
    (203/10)/n ≤ Real.log (1+21/n) := by
  have n0 : 0 < n := by linarith
  have np : 0 < 1+21/n := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos np)
  rw [← one_div]
  have e : 1/(1+21/n) = n/(n+21) := by field_simp
  rw [e]
  have eq : 1-n/(n+21)=21/(n+21) := by field_simp
  rw [eq]
  apply (div_le_div_iff₀ n0 (by positivity)).mpr
  linarith

/-- If V and R are the path-maximum sum and total initial mass, then
the all-neighbors threshold yields a margin exceeding n/30 after the Hall cutoff discount. -/
theorem all_neighbors {n g V R : ℝ} (hn : 650 ≤ n)
    (hg : 229/1000*n ≤ g) (hg' : g ≤ 234/1000*n)
    (hv : V ≤ 1270/1000*g*(420/10000))
    (hr : R ≤ 1270/1000*g*(924/10000)*n/(1-(63/1000))) :
    let B := (1422:ℝ)/1000*g^2/2-g
    let U := 21/n
    0 < B ∧ 0 < 1/U-V/2 ∧
      n/30 < B * Real.log (1+U) - R/(1/U-V/2) := by
  have n0 : 0 < n := by linarith
  have g0 : 0 < g := by linarith
  have sq := mul_self_le_mul_self (show 0 ≤ 229/1000*n by positivity) hg
  have bn := mul_le_mul_of_nonneg_right hn n0.le
  have b : (369:ℝ)/10000 * n^2 ≤ 1422/1000*g^2/2-g := by linarith only [sq,bn,hg',n0]
  have bp : 0 < (1422:ℝ)/1000*g^2/2-g := lt_of_lt_of_le (by positivity) b
  have v : V ≤ (1250:ℝ)/100000*n := by linarith only [hv,hg',n0]
  have r : R ≤ (2931:ℝ)/100000*n^2 := by
    rw [show (1:ℝ)-(63/1000) = 937/1000 by norm_num] at hr
    linarith only [hr,mul_le_mul_of_nonneg_right hg' n0.le,sq_nonneg n]
  have div : 1/(21/n) = n/21 := by field_simp
  have a : n/(242/10) ≤ 1/(21/n)-V/2 := by rw [div];linarith only [v,n0]
  have ap : 0 < 1/(21/n)-V/2 := lt_of_lt_of_le (by positivity) a
  have upper : R/(1/(21/n)-V/2) ≤ (242/10)*(2931/100000)*n := by
    apply (div_le_iff₀ ap).mpr
    linarith only [r,mul_le_mul_of_nonneg_left a n0.le]
  have lower : 369/10000*(203/10)*n ≤ (1422/1000*g^2/2-g)*Real.log (1+21/n) := by
    calc
      _ = 369/10000*n^2*((203/10)/n) := by field_simp; ring
      _ ≤ _ := mul_le_mul b (log_leaf hn) (by positivity) bp.le
  exact ⟨bp,ap,by linarith only [upper,lower,n0]⟩

end
end TreeAudit.LineTerminal

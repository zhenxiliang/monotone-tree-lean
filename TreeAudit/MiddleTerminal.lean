import TreeAudit.MiddleEndpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A final-layer variant of C7. Use every immediate successor in the
off-center test, with terminal slope 120/n, and transfer to the full
jump tail. The budget here is per candidate center. -/
namespace TreeAudit.MiddleTerminal
open TreeAudit.MiddleAsymptotic
noncomputable section

theorem log_two : Real.log 2 < 7/10 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)).mpr
  calc
    _ < ((7:ℝ)/400+1)^40 := by norm_num
    _ ≤ (Real.exp (7/400))^40 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul];congr 1;norm_num

theorem log_leaf {n : ℝ} (hn : 2450 ≤ n) :
    114/n ≤ Real.log (1+120/n) := by
  have n0 : 0 < n := by linarith
  have np : 0 < 1+120/n := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos np)
  rw [← one_div]
  have e : 1/(1+120/n) = n/(n+120) := by field_simp
  rw [e]
  have eq : 1-n/(n+120)=120/(n+120) := by field_simp
  rw [eq]
  apply (div_le_div_iff₀ n0 (by positivity)).mpr
  linarith

theorem bounds_g {d : ℕ} (hd : 1900 ≤ d) :
    let n := threshold d+1
    let g := n-(d-1)
    (226:ℝ)/1000*n ≤ g ∧ (g:ℝ) ≤ (231:ℝ)/1000*n := by
  obtain ⟨h1,h2,h3,_,_⟩ := bounds hd
  have hn := (threshold_spec d).1
  have h : 226*(threshold d+1) ≤ 1000*(threshold d+1-(d-1)) ∧
      1000*(threshold d+1-(d-1)) ≤ 231*(threshold d+1) := by omega
  dsimp
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num),mul_comm _ (1000:ℝ)]
    exact_mod_cast h.1
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num),mul_comm _ (1000:ℝ)]
    exact_mod_cast h.2

/-- If V and R are the path-maximum sum and total initial mass, then
the all-neighbors threshold yields a margin exceeding n/10 even with 2^n targets. -/
theorem all_neighbors {n g V R : ℝ} (hn : 2450 ≤ n)
    (hg : 226/1000*n ≤ g) (hg' : g ≤ 231/1000*n)
    (hv : V ≤ 1064/1000*g*(945/100000))
    (hr : R ≤ 1064/1000*g*(80/1000)*n/(1-(13/100))) :
    let B := (14:ℝ)/10*g^2/2-g
    let U := 120/n
    0 < B ∧ 0 < 1/U-V/2 ∧
      n/10 < B * Real.log (1+U) - R/(1/U-V/2) - n * Real.log 2 := by
  have n0 : 0 < n := by linarith
  have g0 : 0 < g := by linarith
  have sq := mul_self_le_mul_self (show 0 ≤ 226/1000*n by positivity) hg
  have bn := mul_le_mul_of_nonneg_right hn n0.le
  have b : (35:ℝ)/1000 * n^2 ≤ 14/10*g^2/2-g := by linarith only [sq,bn,hg',n0]
  have bp : 0 < (14:ℝ)/10*g^2/2-g := lt_of_lt_of_le (by positivity) b
  have v : V ≤ (233:ℝ)/100000*n := by linarith only [hv,hg',n0]
  have r : R ≤ (2265:ℝ)/100000*n^2 := by
    rw [show (1:ℝ)-(13/100) = 87/100 by norm_num] at hr
    linarith only [hr,mul_le_mul_of_nonneg_right hg' n0.le,sq_nonneg n]
  have div : 1/(120/n) = n/120 := by field_simp
  have a : n/140 ≤ 1/(120/n)-V/2 := by rw [div];linarith only [v,n0]
  have ap : 0 < 1/(120/n)-V/2 := lt_of_lt_of_le (by positivity) a
  have upper : R/(1/(120/n)-V/2) ≤ 140*(2265/100000)*n := by
    apply (div_le_iff₀ ap).mpr
    linarith only [r,mul_le_mul_of_nonneg_left a n0.le]
  have lower : 35/1000*114*n ≤ (14/10*g^2/2-g)*Real.log (1+120/n) := by
    calc
      _ = 35/1000*n^2*(114/n) := by field_simp; ring
      _ ≤ _ := mul_le_mul b (log_leaf hn) (by positivity) bp.le
  exact ⟨bp,ap,by linarith only [upper,lower,mul_lt_mul_of_pos_left log_two n0,n0]⟩

theorem all_neighbors_actual {d : ℕ} (hd : 1900 ≤ d) :
    let n := threshold d+1
    let g : ℝ := (↑(n-(d-1) : ℕ) : ℝ)
    ∀ V R : ℝ, V ≤ 1064/1000*g*(945/100000) →
      R ≤ 1064/1000*g*(80/1000)*n/(1-(13/100)) →
      let B := (14:ℝ)/10*g^2/2-g
      let U := 120/(n:ℝ)
      0 < B ∧ 0 < 1/U-V/2 ∧
        (n:ℝ)/10 < B * Real.log (1+U) - R/(1/U-V/2) - n * Real.log 2 := by
  obtain ⟨h1,h2⟩ := bounds_g hd
  have hn : 2450 ≤ threshold d+1 := (location hd).2.2
  intro n g V R hv hr
  apply all_neighbors _ h1 h2 hv hr
  exact_mod_cast hn
end
end TreeAudit.MiddleTerminal

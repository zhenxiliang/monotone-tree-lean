import TreeAudit.LineTerminal
import TreeAudit.LowerLogarithms

/-! Kernel-checked logarithmic inequalities for C7. A rational comparison
of integer powers suffices on either side of exp. -/
namespace TreeAudit.LineLogarithms
open TreeAudit.LineTerminal
open TreeAudit.LowerLogarithms (lower upper)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem log_351 : (585:ℝ)/100 < Real.log 351 := by
  have h := lower (a:=585) (b:=100) (r:=4096) (x:=351) (y:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem log_early_high : Real.log ((1000:ℝ)/774) < 2563/10000 :=
  upper (r:=512) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem log_early_low : Real.log ((1000:ℝ)/226) < 14875/10000 :=
  upper (r:=8192) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem log_g3 : (300:ℝ)/100 < Real.log (1+19*(120/100)) := by
  rw [show (1:ℝ)+19*(120/100)=2380/100 by norm_num]
  exact lower (r:=2048) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem log_g4 : (194:ℝ)/100 < Real.log (1+5*(120/100)) := by
  rw [show (1:ℝ)+5*(120/100)=700/100 by norm_num]
  exact lower (r:=2048) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem log_g14 : (1025:ℝ)/1000 < Real.log (1+(15/10)*(120/100)) := by
  rw [show (1:ℝ)+(15/10)*(120/100)=2800/1000 by norm_num]
  exact lower (r:=512) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem log_large {x : ℝ} (hx : 650 ≤ x) : Real.log x < 105/10000*x := by
  have p : x>0 := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ)<x/1024 by positivity)
  rw [Real.log_div p.ne' (by norm_num)] at h1
  have h2 : Real.log 1024 = (10:ℝ) * Real.log 2 := by
    rw [show (1024:ℝ) = 2^10 by norm_num,Real.log_pow];norm_num
  rw [h2] at h1
  linarith only [log_two,hx,h1]

theorem log_small {x : ℝ} (hx : 650 ≤ x) : Real.log (x/4) < 8/1000*x := by
  have p : x>0 := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ)<(x/4)/128 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h1
  have h2 : Real.log 128 = (7:ℝ) * Real.log 2 := by
    rw [show (128:ℝ) = 2^7 by norm_num,Real.log_pow];norm_num
  rw [h2] at h1
  linarith only [log_two,hx,h1]
end TreeAudit.LineLogarithms

import TreeAudit.MiddleTerminal

/-! Kernel-checked logarithmic inequalities for C7. A rational comparison
of integer powers suffices on either side of exp. -/
namespace TreeAudit.MiddleLogarithms
open TreeAudit.MiddleTerminal
variable {a b r x y : ℕ}

theorem lower (hr : 0 < r) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (ha : a < b*r) (bound : (b*r)^r * y < x*(b*r-a)^r) :
    (a:ℝ)/b < Real.log ((x:ℝ)/y) := by
  have pr : 0 < (r:ℝ) := by exact_mod_cast hr
  have pb : 0 < (b:ℝ) := by exact_mod_cast hb
  have px : 0 < (x:ℝ) := by exact_mod_cast hx
  have py : 0 < (y:ℝ) := by exact_mod_cast hy
  have pa : (a:ℝ) < b*r := by exact_mod_cast ha
  have bd : ((b:ℝ)*r)^r*y < x*((b:ℝ)*r-a)^r := by
    have h := (Nat.cast_lt (α:=ℝ)).mpr bound
    push_cast [ha.le] at h
    exact h
  have pd := sub_pos.mpr pa
  have arg : (a:ℝ)/((b:ℝ)*r) < 1 := (div_lt_one (by positivity)).mpr pa
  apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
  calc
    _ = (Real.exp ((a:ℝ)/(b*r : ℝ)))^r := by
      rw [← Real.exp_nat_mul];congr 1;field_simp;ring
    _ ≤ (1/(1-(a:ℝ)/(b*r : ℝ)))^r := pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_bound_div_one_sub_of_interval (by positivity) arg) _
    _ = (((b:ℝ)*r)/(b*r-a:ℝ))^r := by
      congr 1
      rw [sub_div' (by positivity : (b:ℝ)*r ≠ 0),one_mul,div_div_eq_mul_div,one_mul]
    _ < _ := by
      rw [div_pow]
      exact (div_lt_div_iff₀ (by positivity) py).mpr bd

theorem upper (hr : 0 < r) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (bound : x*(b*r)^r < (b*r+a)^r*y) :
    Real.log ((x:ℝ)/y) < (a:ℝ)/b := by
  have pr : 0 < (r:ℝ) := by exact_mod_cast hr
  have pb : 0 < (b:ℝ) := by exact_mod_cast hb
  have px : 0 < (x:ℝ) := by exact_mod_cast hx
  have py : 0 < (y:ℝ) := by exact_mod_cast hy
  have bd : (x:ℝ)*((b:ℝ)*r)^r < ((b:ℝ)*r+a)^r*y := by exact_mod_cast bound
  apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
  calc
    _ < (((b:ℝ)*r+a)/(b*r:ℝ))^r := by
      rw [div_pow]
      exact (div_lt_div_iff₀ py (by positivity)).mpr bd
    _ = (a/((b:ℝ)*r)+1)^r := by congr 1;field_simp;ring
    _ ≤ (Real.exp ((a:ℝ)/((b:ℝ)*r)))^r := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul];congr 1;field_simp;ring

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem log_234 : (545:ℝ)/100 < Real.log 234 := by
  have h := lower (a:=545) (b:=100) (r:=4096) (x:=234) (y:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem log_early_high : Real.log ((1000:ℝ)/774) < 2563/10000 :=
  upper (r:=512) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem log_early_low : Real.log ((1000:ℝ)/226) < 14875/10000 :=
  upper (r:=8192) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem log_g3 : (300:ℝ)/100 < Real.log (1+19*(113/100)) := by
  rw [show (1:ℝ)+19*(113/100)=2247/100 by norm_num]
  exact lower (r:=2048) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem log_g5 : (180:ℝ)/100 < Real.log (1+5*(113/100)) := by
  rw [show (1:ℝ)+5*(113/100)=665/100 by norm_num]
  exact lower (r:=2048) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem log_g12 : (105:ℝ)/100 < Real.log (1+(18/10)*(113/100)) := by
  rw [show (1:ℝ)+(18/10)*(113/100)=3034/1000 by norm_num]
  exact lower (r:=512) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem log_large {x : ℝ} (hx : 2450 ≤ x) : Real.log x < 35/10000*x := by
  have p : x>0 := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ)<x/2048 by positivity)
  rw [Real.log_div p.ne' (by norm_num)] at h1
  have h2 : Real.log 2048 = (11:ℝ) * Real.log 2 := by
    rw [show (2048:ℝ) = 2^11 by norm_num,Real.log_pow];norm_num
  rw [h2] at h1
  linarith only [log_two,hx,h1]

end TreeAudit.MiddleLogarithms

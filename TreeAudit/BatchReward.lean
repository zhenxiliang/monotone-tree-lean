import TreeAudit.BatchCalc
import TreeAudit.BatchFees

/-! Compare the eight integer payments to natural logarithms, retaining
the Hall discount. Propagate the first margin to all earlier singles. -/
namespace TreeAudit.Batch.Recipe
open Finset hiding val
open Route PsiFixed FeeFixed LogFixed HallFixed
noncomputable section
variable {r : Recipe} (v : r.Valid) {i t : ℕ}
set_option maxHeartbeats 800000

include v in
theorem len_fits (hi : t ≤ r.h) : r.len t ≤ r.n-t := by
  have gap := v.gmin
  have small := len_small r t
  unfold g at gap
  omega

include v in
theorem count_pos (hi : t ≤ r.h) : 0 < r.count t := by
  simp only [count,bin_eq]
  split
  · decide
  split
  · exact Nat.choose_pos (hi.trans_lt v.hlt)
  · exact Nat.mul_pos (Nat.choose_pos (hi.trans v.hlt.le)) (Nat.choose_pos (len_fits v hi))

include v in
theorem log_input (t : ℕ) :
    ((r.logTop t:ℝ) / r.logBot t) =
      if 2 ≤ r.len t then 1+r.gain t*r.H else 1+r.gain t := by
  have pg : (0:ℝ) < r.g := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) v.gmin)
  have pq : (0:ℝ) < r.Q := Nat.cast_pos.mpr v.qpos
  unfold logTop logBot H gain val
  split <;> push_cast <;> field_simp

include v in
theorem reward_raw (t : ℕ) :
    val r.Q (r.reward t) ≤ ((r.exponentN t:ℝ) / r.exponentD t) *
      Real.log (if 2 ≤ r.len t then 1+r.gain t*r.H else 1+r.gain t) := by
  have g0 : 0 < r.g := lt_of_lt_of_le (by decide) v.gmin
  have q := v.qpos
  rw [←log_input v]
  apply power_log_le q
  · unfold logBot;split <;> positivity
  · unfold logTop logBot;split <;> exact Nat.le_add_right _ _
  · unfold exponentD;split <;> positivity

include v in
theorem exponent_hall :
    (r.exponentN r.h:ℝ) / r.exponentD r.h = FlatHall.limit r.n r.h r.cap := by
  have k : 1000 ≤ r.K := by
    have h := v.cap1
    rw [cap,le_div_iff₀ (by norm_num),one_mul] at h
    exact_mod_cast h
  have hi : 2000*r.g ≤ r.K*r.g^2 := by
    have low : 2000 ≤ r.K*r.g := by
      have bound := Nat.mul_le_mul k v.gmin
      omega
    rw [pow_two,←mul_assoc]
    exact Nat.mul_le_mul_right _ low
  rw [exponentN,exponentD,if_pos rfl,if_pos rfl,Nat.cast_sub hi]
  change _ = r.cap * (r.g:ℝ)^2 / 2 - r.g
  unfold cap
  push_cast
  ring

include v in
theorem exponent_single (hi : t < r.h) (he : r.len t = 1) :
    (r.exponentN t:ℝ) / r.exponentD t = r.demand t := by
  have pg : (0:ℝ) < r.g := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) v.gmin)
  rw [exponentN,exponentD,if_neg hi.ne,if_neg hi.ne,if_pos he,demand,H]
  push_cast
  field_simp

include v in
theorem exponent_group (hi : t < r.h) (he : r.len t ≠ 1) :
    (r.exponentN t:ℝ) / r.exponentD t = r.group t/r.H := by
  have pg : (0:ℝ) < r.g := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) v.gmin)
  have cap : (r.len t+1)*(r.g+r.L) ≤ (r.n-t)*r.g := by
    apply (Nat.mul_le_mul_right _ (show r.len t+1 ≤ 16 by have := len_small r t;omega)).trans
    apply le_trans _ (Nat.mul_le_mul_right r.g (show 86 ≤ r.n-t by
      have := v.gmin;unfold g at this;omega))
    have := v.small
    omega
  rw [exponentN,exponentD,if_neg hi.ne,if_neg hi.ne,if_neg he,Nat.cast_mul,
    Nat.cast_sub cap,group,slack,Nat.cast_sub (len_pos hi),H]
  push_cast
  field_simp
  ring

include v in
theorem reward_price (hi : t ≤ r.h) :
    val r.Q (r.reward t) + Real.log (population r.n t (r.len t):ℝ) ≤
      Real.log (r.price t) + Real.log (r.count t:ℝ) := by
  have z := reward_raw v t
  have hH := v.H_pos
  have u := gain_pos v hi
  rcases hi.eq_or_lt with e|e
  · subst t
    have eq : r.len r.h = 0 := if_pos rfl
    have pos : (0:ℝ)<r.n.choose r.h := Nat.cast_pos.mpr (Nat.choose_pos v.hlt.le)
    rw [exponent_hall v,if_neg (by omega)] at z
    rw [price,if_pos rfl,FlatHall.price,population,if_pos eq,count,if_pos rfl,
      Real.log_mul (by positivity) (by positivity),Real.log_div pos.ne' (by norm_num),
      Real.log_rpow (by positivity),Nat.cast_ofNat]
    linarith only [z]
  · have hp := len_pos e
    rw [price,if_neg e.ne,population,if_neg hp.ne',count,if_neg e.ne]
    by_cases one : r.len t = 1
    · rw [exponent_single v e one,if_neg (by omega)] at z
      rw [if_pos one,if_pos one,if_pos one,Real.log_rpow (by positivity),bin_eq]
      exact add_le_add z le_rfl
    · rw [exponent_group v e one,if_pos (by omega)] at z
      rw [if_neg one,if_neg one,if_neg one,Real.log_rpow (by positivity),bin_eq,bin_eq]
      exact add_le_add z le_rfl

include v in
theorem checked_margin (hi : t ≤ r.h) (ok : r.pays t = true) :
    Real.log r.n < Real.log (r.price t) - val r.Q (r.loss t) -
      Real.log (population r.n t (r.len t):ℝ) := by
  have c := hi_scaled v.qpos (count_pos v hi)
  have n := hi_scaled v.qpos (show 0 < r.n by have := v.size;omega)
  have z : val r.Q (r.loss t + LogFixed.hi r.Q (r.count t) + LogFixed.hi r.Q r.n) <
      val r.Q (r.reward t) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr (of_decide_eq_true ok)) (Nat.cast_pos.mpr v.qpos)
  rw [val_add,val_add] at z
  linarith only [z,c,n,reward_price v hi]

include v in
theorem early_count (hi : i < r.T) :
    Real.log (r.n.choose (i+1):ℝ) ≤ Real.log (r.n.choose (i+2):ℝ) + 2 := by
  have gap := v.gap
  unfold g at gap
  unfold T at hi
  have hn := v.size
  have li : i+2 ≤ r.n := by omega
  have bound : r.n.choose (i+1) ≤ 4*r.n.choose (i+2) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<r.n-(i+1) by omega)
    rw [←Nat.choose_succ_right_eq,mul_assoc 4,mul_left_comm 4]
    exact Nat.mul_le_mul_left _ (show i+2 ≤ 4*(r.n-(i+1)) by omega)
  have h : (r.n.choose (i+1):ℝ) ≤ 4*(r.n.choose (i+2):ℝ) := by exact_mod_cast bound
  have p : (0:ℝ) < r.n.choose (i+1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have q : (0:ℝ) < r.n.choose (i+2) := Nat.cast_pos.mpr (Nat.choose_pos li)
  have hh := Real.log_le_log p h
  have log4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [LineTerminal.log_two]
  rw [Real.log_mul (by norm_num) q.ne'] at hh
  linarith only [hh,log4]

include v in
theorem early_price (hi : i ≤ r.T) :
    Real.log (r.price i) - Real.log (population r.n i (r.len i):ℝ) =
      ((r.n-i:ℕ):ℝ)*(Real.log (1+r.gain r.T)/(2*r.H)) -
        Real.log (r.n.choose (i+1):ℝ) := by
  have st := v.start_pos
  have low := v.low
  unfold T at low hi
  have lt : i < r.h := by omega
  have one : r.len i = 1 := by unfold len;split_ifs <;> omega
  have eq : r.gain i = r.gain r.T := by
    unfold gain amount target
    rw [max_eq_right (show i ≤ r.T from hi),max_self]
  have h := gain_pos v lt.le
  rw [price,if_neg lt.ne,if_pos one,Real.log_rpow (by positivity),
    eq,population,one,if_neg (by decide : ¬ (1:ℕ) = 0),if_pos rfl,demand]
  ring

include v in
theorem early_margin (steep : 2 ≤ Real.log (1+r.gain r.T)/(2*r.H)) (hi : t ≤ r.T) :
    Real.log (r.price r.T) - Real.log (population r.n r.T (r.len r.T):ℝ) ≤
      Real.log (r.price t) - Real.log (population r.n t (r.len t):ℝ) := by
  induction hi using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i h ih =>
    apply ih.trans
    rw [early_price v h,early_price v h.le]
    have e : r.n-i=r.n-(i+1)+1 := by
      have hh := v.hlt
      unfold T at h
      omega
    rw [e,Nat.cast_add_one]
    linarith only [steep,early_count v h]

include v in
theorem reward_margin (checks : ∀ t, r.T ≤ t → t ≤ r.h → r.pays t = true)
    (steep : 2 ≤ Real.log (1+r.gain r.T)/(2*r.H)) (_a : r.start ≤ t) (b : t ≤ r.h) :
    Real.log r.n < Real.log (r.price t) - val r.Q (r.loss (r.target t)) -
      Real.log (population r.n t (r.len t):ℝ) := by
  rcases le_total r.T t with h|h
  · rw [target,max_eq_left h]
    exact checked_margin v b (checks _ h b)
  · rw [target,max_eq_right h]
    have hi : r.T ≤ r.h := Nat.sub_le _ _
    linarith only [early_margin v steep h,checked_margin v hi (checks _ le_rfl hi)]

end
end TreeAudit.Batch.Recipe

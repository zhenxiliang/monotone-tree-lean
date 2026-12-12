import TreeAudit.BatchReward

/-! A single integer check per late layer controls all earlier active
targets and hence the total initial potential. -/
namespace TreeAudit.Batch.Recipe
open Finset hiding val
open Route PsiFixed Assemble
noncomputable section
variable {r : Recipe} (v : r.Valid)
  (checks : ∀ t, r.T ≤ t → t ≤ r.h → r.pays t = true)
  (steep : 2 ≤ Real.log (1+r.gain r.T)/(2*r.H))
  {h : Cube r.n → ℝ} {F : Family r.n}

private theorem one_rate {m R D N : ℝ} (hn : 0 < N) (hd : 0 < D) (hm : 0 ≤ m)
    (save : Real.log N < Real.log D - R - Real.log m) :
    m * (Real.exp R / D) ≤ 1/N := by
  rcases hm.eq_or_lt with e|hp
  · rw [←e,zero_mul];positivity
  have hh := Real.exp_le_exp.mpr (show Real.log m+R+Real.log N ≤ Real.log D by linarith)
  rw [Real.exp_add,Real.exp_add,Real.exp_log hp,Real.exp_log hn,Real.exp_log hd] at hh
  rw [←mul_div_assoc,div_le_div_iff₀ hd hn,one_mul]
  exact hh

include v checks steep

theorem by_time {t : ℕ} (hi : t ≤ r.h) :
    (∑ l ∈ lengths (plan v) t,
      (population r.n t l:ℝ) * (Real.exp (val r.Q (r.loss (r.target t))) /
        (fees v).divisor t l)) ≤ 1/(r.n:ℝ) := by
  rcases lt_or_ge t r.start with lo|lo
  · rw [lengths_before v lo,sum_empty];positivity
  rw [lengths_active v lo hi,sum_singleton]
  exact one_rate (Nat.cast_pos.mpr (by have := v.size;omega)) (price_pos v hi)
    (Nat.cast_nonneg _) (reward_margin v checks steep lo hi)

theorem summed :
    (fees v).sumBudget (fun t _ => val r.Q (r.loss (r.target t))) < 1 := by
  unfold Fees.sumBudget
  refine lt_of_le_of_lt (sum_le_sum (fun t ht => by_time v checks steep
    (show t ≤ r.h from (mem_Icc.mp ht).2))) ?_
  have hn : (0:ℝ) < r.n := Nat.cast_pos.mpr (by have := v.size;omega)
  have hz : (Icc (plan v).start (plan v).stop).card < r.n := by
    rw [Nat.card_Icc]
    change r.h+1-r.j < r.n
    have h := v.gmin
    unfold g at h
    omega
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_lt_one hn]
  exact Nat.cast_lt.mpr hz

theorem conclude (kern : ∀ i, r.j ≤ i → i < r.h → Kernel (rule v i) h i)
    (base : Realized r.n r.j F)
    (hs : ∀ b ∈ targets (plan v), (fees v).Q h r.j F b ≤
      Real.exp (val r.Q (r.loss (r.target b.due))) / (fees v).D b) :
    Embeds (r.h+1) r.n :=
  (fees v).embed_of_budget kern F base (fun t _ => val r.Q (r.loss (r.target t)))
    hs (summed v checks steep)

end
end TreeAudit.Batch.Recipe

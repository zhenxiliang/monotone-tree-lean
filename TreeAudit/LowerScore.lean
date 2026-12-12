import TreeAudit.MiddleScore

/-! A sharper smoothing estimate. Uniformly removing one of a+1 test
coordinates gives a two-term recurrence for the hypergeometric score.
It makes a smoothing length of order n/j sufficient in the middle band. -/
namespace TreeAudit.LowerScore
open TreeAudit.Prefix TreeAudit.Swap Finset
noncomputable section
variable {n i a d j L : ℕ}

def smooth (n : ℕ) := 38*n/1000

theorem actual (hn : 1300 ≤ n) (hp : 96*n ≤ 125*d) (hi : 37 ≤ i)
    (hid : i ≤ d) (hdn : d < n) (ha : a ≤ 37) :
    score n d i (smooth n) a ≤ ((d:ℝ)/n)^a := by
  apply MiddleScore.envelope (by decide : 0<37) hi hid hdn _ ha
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hdp : 96/125 ≤ (d:ℝ)/n := by
    rw [div_le_div_iff₀ (by norm_num) hn0,mul_comm (d:ℝ) 125]
    exact_mod_cast hp
  have hc : (1-(d:ℝ)/n)/((d:ℝ)/n) ≤ (303:ℝ)/1000 := by
    apply (div_le_iff₀ (by linarith)).mpr;linarith
  have hh : 1000*(n:ℝ)+377807 ≤ 37000*(smooth n:ℝ) := by
    exact_mod_cast (show 1000*n+377807 ≤ 37000*smooth n by unfold smooth;omega)
  push_cast;linarith only [hh,hc]

end
end TreeAudit.LowerScore

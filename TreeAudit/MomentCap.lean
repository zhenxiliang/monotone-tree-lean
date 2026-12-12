import TreeAudit.MomentInterface
import TreeAudit.PsiFixed

/-! Cross-multiplied cap test with the third adjacent pair at L = 9.
An integer lower approximation to the residual ratio suffices. -/
namespace TreeAudit.MomentCheck
open PsiFixed Route Refined Moment
noncomputable section

theorem offset9 : offset 9 3 = 2/143 := by
  norm_num [offset,gap,Swap.coeff,show (12:ℕ).choose 3 = 220 by decide,
    show (13:ℕ).choose 4 = 715 by decide]

theorem residual9 (M : ℝ) : residual 9 3 11 M (27/8) = (2:ℝ)^11 / M * (7/2080) := by
  rw [residual,offset9]
  norm_num [gap,Swap.coeff,show (12:ℕ).choose 3 = 220 by decide,
    show (13:ℕ).choose 4 = 715 by decide]

theorem cap9 {n : ℕ} {p : Plan n} (a : Data p) (hL : a.ell = 9)
    {Q rr x high y den : ℕ} (hQ : 0 < Q) (hd : 0 < den)
    (hr : val Q rr ≤ residual a.ell 3 p.start a.M (27/8) / a.δ)
    (h : Q*high ≤ y*den+Q*x ∨ 143*Q*den ≤ 141*y*den + 143*x*(Q+rr)) :
    EndCap a (27/8) ((x:ℝ)/den) ((high:ℝ)/den) (val Q y) := by
  have pq : (0:ℝ)<Q := Nat.cast_pos.mpr hQ
  have pd : (0:ℝ)<den := Nat.cast_pos.mpr hd
  rcases h with h|h
  · left
    have s : (Q:ℝ)*high ≤ y*(den:ℝ) + Q*(x:ℝ) := by exact_mod_cast h
    rw [val,←sub_div,div_le_div_iff₀ pd pq]
    linarith only [s]
  · have s : 143*(Q:ℝ)*den ≤ 141*(y:ℝ)*den+143*(x:ℝ)*(Q+rr) := by exact_mod_cast h
    have rnn := (val_nn Q rr).trans hr
    have hc : 0 ≤ residual a.ell 3 p.start a.M (27/8) :=
      by simpa only [zero_mul] using (le_div_iff₀ a.hd).mp rnn
    have hoff : offset a.ell 3 = 2/143 := hL.symm ▸ offset9
    have ha : offset a.ell 3 < 1 := by rw [hoff];norm_num
    right
    refine ⟨3,ha,hc,?_⟩
    refine (div_le_div_of_nonneg_right
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr)
       (show (0:ℝ) ≤ x/(den:ℝ) by positivity)) 1) (sub_nonneg.mpr ha.le)).trans ?_
    rw [div_le_iff₀ (sub_pos.mpr ha),hoff,val,val]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right s pq.le]

end
end TreeAudit.MomentCheck

import TreeAudit.Numbers60
import TreeAudit.MomentCap

/-! The constants needed for the terminal moment criterion at d=60.
Each rounding direction is verified against the exact rational value. -/
namespace TreeAudit.Fixed60
open PsiFixed MomentCheck
set_option maxHeartbeats 1500000

private theorem q_eq : data.Q = 10^80 := rfl
private theorem delta_eq : init.δ = 83/100 := by
  change ((830:ℕ):ℝ)/1000 = 83/100
  norm_num

private theorem m_eq : init.M = (59/40:ℝ)^11 := by
  change PlanFixed.ExternalInit.M data = _
  rw [PlanFixed.ExternalInit.M_eq]
  change (2*(((59:ℕ):ℝ)/(80:ℕ)))^11 = _
  norm_num

theorem d_pos : 0 < val data.Q dUpper :=
  div_pos (Nat.cast_pos.mpr (by decide +kernel)) (Nat.cast_pos.mpr (by decide +kernel))

theorem smooth : init.bound / init.M ≤ val data.Q dUpper := by
  have upper : val data.Q initData.R0 ≤ init.M*(init.δ+val data.Q dUpper) := by
    rw [m_eq,delta_eq,q_eq,show initData.R0 =
      17574846644465968175753191879164205698561747377524153596999427046898337205579677516 from rfl]
    norm_num [val,dUpper]
  rw [div_le_iff₀ init.hm]
  linarith only [init_cost,upper]

theorem mean : (2:ℝ)^P.start / init.M * (data.n-P.start).choose (P.stop-P.start) ≤
    (data.n.choose P.stop:ℝ)*val data.Q muUpper := by
  have c₀ : (69:ℕ).choose 48 = 269807672771096460 := by rw [←HallFixed.bin_eq];decide +kernel
  have c₁ : (80:ℕ).choose 59 = 10100903263463355200 := by rw [←HallFixed.bin_eq];decide +kernel
  change (2:ℝ)^11 / init.M * (69:ℕ).choose 48 ≤ (Nat.choose 80 59:ℝ) * _
  rw [c₀,c₁,m_eq,q_eq]
  norm_num [val,muUpper]

private def widths60 (i : Fin 11) := if i.val = 0 then 1 else if i.val = 1 then 2 else 3

theorem miss :
    Moment.missBound (SpectralFixed.widths data.start initData.q) data.n data.stop ≤ 27/8 := by
  have widths_eq : SpectralFixed.widths 11 initData.q = widths60 := by
    funext i
    obtain ⟨i,hi⟩ := i
    interval_cases i <;> rfl
  change Moment.missBound (SpectralFixed.widths 11 initData.q) 80 59 ≤ 27/8
  rw [widths_eq,Moment.missBound]
  norm_num [Fin.sum_univ_succ,widths60,Moment.excess,max_def]

theorem residual_bound :
    val data.Q rr ≤ Moment.residual init.ell 3 P.start init.M (27/8) / init.δ := by
  change val data.Q rr ≤ Moment.residual 9 3 11 init.M (27/8) / init.δ
  rw [residual9,delta_eq,m_eq,q_eq]
  norm_num [val,rr]

theorem cap {x high y den : ℕ} (hd : 0 < den)
    (h : data.Q*high ≤ y*den+data.Q*x ∨
      143*data.Q*den ≤ 141*y*den+143*x*(data.Q+rr)) :
    Moment.EndCap init (27/8) ((x:ℝ)/den) ((high:ℝ)/den) (val data.Q y) :=
  cap9 init rfl (by decide +kernel) hd residual_bound h

end TreeAudit.Fixed60

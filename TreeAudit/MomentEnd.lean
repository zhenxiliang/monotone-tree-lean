import TreeAudit.MomentGrid

/-! Endpoints with zero raw weight contribute zero. For all other
endpoints the mesh selects one of the certified upper bounds. -/
namespace TreeAudit.Moment
open Finset Route Assemble
open Refined (Data)
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {a : Data p}
  {B : Family n} {E : Cube n} {m D h₀ U R₀ μ J left right high P : ℝ}

theorem rawW_pos_iff (B : Family n) (hm : 0 < a.M) (E : Cube n) :
    0 < rawW B a.M E ↔ PrefixBridge.Reachable B E := by
  rw [rawW,mul_pos_iff_of_pos_left (inv_pos.mpr hm),Nat.cast_pos,card_pos]
  simp [PrefixBridge.Reachable,Finset.Nonempty]

theorem tau_sub (a : Data p) (B : Family n) (E : Cube n) :
    Tau.tau B p.stop a.ell a.δ a.M E - a.δ * a.kernel B E =
       rawW B a.M E * a.kernel B E := by
  rw [Tau.tau,Tau.base,add_mul]
  exact add_sub_cancel_left _ _

theorem EndCap.actual (sel : a.Selected B h₀) (miss : MeanMiss B p.stop m)
    (he : E ∈ level n p.stop) (hw : 0 < rawW B a.M E)
    (hl : left ≤ a.δ*a.kernel B E) (hh : Tau.tau B p.stop a.ell a.δ a.M E ≤ high)
    (d : EndCap a m left high P) :
    rawW B a.M E * a.kernel B E ≤ P := by
  rcases d with h|⟨k,ha,hr,h⟩
  · rw [←tau_sub]
    exact (sub_le_sub hh hl).trans h
  · exact (cap k a.hd a.hm (realized_info sel.realized).2 (mem_level.mp he)
      (miss E he ((rawW_pos_iff B a.hm E).mp hw)) hl ha hr).trans h

theorem end_tilt (hD : 0 < D) (he : E ∈ level n p.stop)
    (hz : a.δ*a.kernel B E ≤ right) (hp : 0 < right) (hr : right ≤ 1) :
    0 < tilt D (a.δ*(1/right-1)) ∧
    tilt D (a.δ*(1/right-1)) ≤ tilt D (weighted B a.ell a.M E) := by
  have hd := a.hd
  have hmin : 0 ≤ a.δ*(1/right-1) :=
    mul_nonneg hd.le (sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by rwa [one_mul])))
  refine ⟨tilt_nonneg hD hmin,?_⟩
  rw [Data.kernel,kernel_at_top _ _ _ _ (mem_level.mp he),←div_eq_mul_inv] at hz
  have den := add_pos_of_pos_of_nonneg hd (weighted_nonneg B a.ell a.hm E)
  have low := (div_le_iff₀ den).mp hz
  have aux : a.δ*(1/right-1) ≤ weighted B a.ell a.M E := by
    rw [mul_sub,←mul_div_assoc,mul_one,sub_le_iff_le_add,div_le_iff₀ hp]
    rwa [add_comm,mul_comm]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left aux (by norm_num)) hD.le)) (by norm_num)

namespace Final
variable (g : Final a U R₀ m D μ J)

def exponent (B : Family n) (E : Cube n) : ℝ :=
  (g.K * (g.mesh.selected B E).first) * (rawW B a.M E * a.kernel B E)

theorem mass_nn (hR : a.M*a.δ + a.bound ≤ R₀) : 0 ≤ g.K := by
  have r := (add_nonneg (mul_nonneg a.hm.le a.hd.le) a.hb).trans hR
  exact (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (scale_nn _ _ _)) (mul_nonneg r zero_le_one)).trans g.mass

theorem first_nn (B : Family n) (E : Cube n) : 0 ≤ (g.mesh.selected B E).first := by
  let s := g.mesh.selected B E
  have hr := (s.arg p.start false).nonneg.trans (s.arg p.start false).mono
  rw [Tau.Strip.first,if_neg (by decide : ¬0=1)]
  exact hr.trans (le_max_left _ _)

theorem exponent_nn (hR : a.M*a.δ + a.bound ≤ R₀) (he : E ∈ level n p.stop) :
    0 ≤ g.exponent B E :=
  mul_nonneg (mul_nonneg (g.mass_nn hR) (g.first_nn B E))
    (mul_nonneg (rawW_nonneg B a.hm E) (a.pos B E (mem_level.mp he).le).le)

theorem edge (hR : a.M*a.δ + a.bound ≤ R₀) (sel : a.Selected B h₀)
    (miss : MeanMiss B p.stop m) (he : E ∈ level n p.stop) :
    Real.exp (g.exponent B E) - 1 ≤ rawW B a.M E * tilt D (weighted B a.ell a.M E) * J := by
  have hw := rawW_nonneg B a.hm E
  rcases eq_or_lt_of_le hw with h|h
  · simp [exponent,←h]
  have he' := (mem_level.mp he).le
  have hp := a.pos B E he'
  obtain ⟨lo,hi,_,top⟩ := g.mesh.pick_spec (B:=B) he'
  obtain ⟨P,hCap,pay⟩ := g.pay (g.mesh.pick B E)
  have hcap := EndCap.actual sel miss he h lo top hCap
  have pP := (mul_pos h hp).trans_le hcap
  obtain ⟨pr,r1,hJ⟩ := pay pP
  obtain ⟨f0,hF⟩ := end_tilt g.pos he hi pr r1
  exact endpoint (mul_nonneg (g.mass_nn hR) (g.first_nn B E)) hw hp.le pP hcap
    ((le_div_iff₀ a.hd).mpr (by rwa [mul_comm])) f0 hF hJ

end Final
end
end TreeAudit.Moment

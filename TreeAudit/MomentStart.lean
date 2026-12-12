import TreeAudit.RiseFixed
import TreeAudit.MomentInterface

/-! An integer check of the variable terminal amplitude. A full-size
amplitude may always be used. Smaller values use the τ-dependent cap. -/
namespace TreeAudit.MomentCheck
open Finset hiding val
open PsiFixed FeeFixed RiseFixed FixedLine PlanFixed TauCalc

def capFloor (p : Program) (t : ℕ) :=
  p.Q*(p.n-t)*p.roomD / p.roomN t

def tight (p : Program) (t den low : ℕ) :=
  p.Q + up (p.Q*p.ell*(den-low)) ((p.n-t)*den)

def starts (p : Program) (t l den low u : ℕ) : Bool :=
  if p.moment t l ≤ u then true else
    decide (2 ≤ l ∧ 0 < capFloor p t) &&
    RiseFixed.test p.Q (theta p.Q (p.moment t l) (capFloor p t)) (tight p t den low) u

noncomputable section
variable {p : Program} {e : ExternalInit p} {t l den low u : ℕ}

theorem cap_floor (ok : p.planOK=true) (hl : p.start ≤ t) (ht : t<p.stop) :
    val p.Q (capFloor p t) ≤ ((Program.plan ok).rule t).ceiling (p.n-t) := by
  have hQ : (0:ℝ) < p.Q := Nat.cast_pos.mpr (Program.header ok).1
  have hr := Program.roomN_pos ok hl ht
  change val p.Q (capFloor p t) ≤ ((p.n-t:ℕ):ℝ) / (Program.rule ok t).room
  rw [(Program.rule_spec ok hl ht).1]
  apply le_trans (div_le_div_of_nonneg_right
    (BudgetFixed.down_real (p.Q*(p.n-t)*p.roomD) hr) hQ.le)
  rw [Nat.cast_mul,Nat.cast_mul,div_div_eq_mul_div]
  exact le_of_eq (by field_simp;ring)

theorem tight_upper (ok : p.planOK=true) (ht : t<p.stop)
    (hd : 0<den) (hs : low≤den) :
    1 + (p.ell:ℝ)/(p.n-t:ℕ)*(1-(low:ℝ)/den) ≤ val p.Q (tight p t den low) := by
  have hQ := (Program.header ok).1
  have hg : 0 < p.n-t := by have := (Program.header ok).2.2.1;omega
  have pq : (0:ℝ) < p.Q := Nat.cast_pos.mpr hQ
  have pg : (0:ℝ) < (p.n-t:ℕ) := Nat.cast_pos.mpr hg
  have pd : (0:ℝ) < den := Nat.cast_pos.mpr hd
  rw [tight,val_add,val_eq _ hQ]
  refine add_le_add le_rfl (le_trans ?_ (val_up hQ _ (Nat.mul_pos hg hd)))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hs,Nat.cast_mul]
  exact le_of_eq (by field_simp;ring)

theorem start_valid (hp : p.checked=true) (he : e.ok=true)
    (hl : p.start ≤ t) (ht : t<p.stop) (hd : 0<den) (hs : low≤den)
    (ok : starts p t l den low u=true) :
    Moment.Start (e.data hp he) t l (val p.Q (p.moment t l)) ((low:ℝ)/den) (val p.Q u) := by
  let planOK := Program.validPlan hp
  let C := ((Program.plan planOK).rule t).ceiling (p.n-t)
  let U := val p.Q (p.moment t l)
  let b := 1+(p.ell:ℝ)/(p.n-t:ℕ)*(1-(low:ℝ)/den)
  let a := Real.log (1+U*C)/C
  have cp : 0 < C := Route.Rule.ceiling_pos _ (by have := (Program.header planOK).2.2.1;omega)
  have dp : (0:ℝ)<den := Nat.cast_pos.mpr hd
  have bp : 0 < b := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one dp).mpr (by exact_mod_cast hs))))
  have mp : 0 < min C b := lt_min cp bp
  have hQ := (Program.header planOK).1
  change (if 2 ≤ l then Moment.rise a (min C b) ≤ val p.Q u else U ≤ val p.Q u)
  unfold starts at ok
  split at ok
  · rename_i large
    have ub : U ≤ val p.Q u := val_mono p.Q large
    split
    · refine (rise_mono (le_refl a) mp (min_le_left _ _)).trans (le_trans ?_ ub)
      have pos : 0 < 1+U*C := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (val_nn _ _) cp.le)
      rw [Moment.rise,show a*C=Real.log (1+U*C) from div_mul_cancel₀ _ cp.ne',
        Real.exp_log pos,add_sub_cancel_left,mul_div_cancel_right₀ _ cp.ne']
    · exact ub
  · obtain ⟨par,test⟩ := Bool.and_eq_true _ _ |>.mp ok
    obtain ⟨ge,fpos⟩ := of_decide_eq_true par
    rw [if_pos ge]
    exact (rise_mono (theta_bound hQ fpos _ (cap_floor planOK hl ht)) mp
      ((min_le_right _ _).trans (tight_upper planOK ht hd hs))).trans (rise_test hQ test)
end
end TreeAudit.MomentCheck

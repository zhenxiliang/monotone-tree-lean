import TreeAudit.MomentScalar
import TreeAudit.TauVerify
import TreeAudit.ReverseRows

/-! Verify bounds on (exp(a*b) - 1)/b by reversing the exponential
with certified logarithms. The second argument may be rounded upwards. -/
namespace TreeAudit.RiseFixed
open PsiFixed FeeFixed LogFixed FixedLine
variable {Q a b u c : ℕ}

def floorLog (Q u c : ℕ) := lo Q (Q*Q + u*c) (Q*Q)
def ceilLog (Q u c : ℕ) := hi Q (Q*Q + u*c) - lo Q (Q*Q) 1
def theta (Q u c : ℕ) := up (Q * ceilLog Q u c) c
def test (Q a b u : ℕ) : Bool := decide (0 < b ∧ a*b ≤ Q * floorLog Q u b)

noncomputable section

theorem ratio_eq (hQ : 0 < Q) (u c : ℕ) :
    ((↑(Q*Q+u*c : ℕ)):ℝ)/(↑(Q*Q:ℕ):ℝ) = 1+val Q u*val Q c := by
  unfold val
  push_cast
  have hp : (0:ℝ)<Q := Nat.cast_pos.mpr hQ
  field_simp

theorem floor_bound (hQ : 0 < Q) (u c : ℕ) :
    val Q (floorLog Q u c) ≤ Real.log (1+val Q u*val Q c) := by
  rw [← ratio_eq hQ]
  exact lo_scaled hQ (by positivity) (Nat.le_add_right _ _)

theorem ceil_ratio (hQ : 0 < Q) {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    Real.log ((x:ℝ)/y) ≤ val Q (hi Q x - lo Q y 1) := by
  have l := lo_scaled (x:=y) (y:=1) hQ (by decide) hy
  rw [Nat.cast_one,div_one] at l
  rw [Real.log_div (by positivity) (by positivity)]
  apply (sub_le_sub (hi_scaled hQ hx) l).trans
  rcases le_total (lo Q y 1) (hi Q x) with h|h
  · exact le_of_eq (val_sub Q h).symm
  · exact (sub_nonpos.mpr (val_mono Q h)).trans (val_nn _ _)

theorem ceil_bound (hQ : 0 < Q) (u c : ℕ) :
    Real.log (1+val Q u*val Q c) ≤ val Q (ceilLog Q u c) := by
  rw [← ratio_eq hQ]
  exact ceil_ratio hQ (by positivity) (by positivity)

theorem theta_bound (hQ : 0<Q) (hc : 0<c) (u : ℕ)
    {C : ℝ} (low : val Q c ≤ C) :
    Real.log (1+val Q u*C)/C ≤ val Q (theta Q u c) := by
  have hq : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
  have cp : 0 < val Q c := by unfold val; positivity
  refine (cap_antitone (val_nn _ _) cp low).trans ?_
  refine (div_le_div_of_nonneg_right (ceil_bound hQ u c) cp.le).trans ?_
  apply le_trans _ (val_up hQ _ hc)
  unfold val
  rw [Nat.cast_mul]
  exact le_of_eq (by field_simp;ring)

theorem rise_mono {x y z w : ℝ} (hx : x ≤ y) (hz : 0 < z) (hw : z ≤ w) :
    Moment.rise x z ≤ Moment.rise y w := by
  have chord := Moment.chord (a:=y) (hz.trans_le hw) hz.le hw
  rw [Moment.rise,div_le_iff₀ hz]
  have ex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx hz.le)
  linarith only [chord,ex]

theorem rise_test (hQ : 0<Q) (ok : test Q a b u = true) :
    Moment.rise (val Q a) (val Q b) ≤ val Q u := by
  obtain ⟨hb,h⟩ := of_decide_eq_true ok
  have hq : (0:ℝ)<Q := Nat.cast_pos.mpr hQ
  have hp : 0 < val Q b := by unfold val;positivity
  have r : val Q a * val Q b ≤ val Q (floorLog Q u b) := by
    have e : (a:ℝ)*b ≤ (Q:ℝ)*floorLog Q u b := by exact_mod_cast h
    unfold val
    rw [div_mul_div_comm,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hq).mpr (by rwa [mul_comm _ (Q:ℝ)])) hq.le
  have e := Real.exp_le_exp.mpr (r.trans (floor_bound hQ u b))
  have pp : 0 < 1+val Q u*val Q b :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (val_nn _ _) hp.le)
  rw [Real.exp_log pp] at e
  rw [Moment.rise,div_le_iff₀ hp]
  linarith

end
end TreeAudit.RiseFixed

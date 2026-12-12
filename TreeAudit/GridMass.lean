import TreeAudit.FixedLine

/-! A12 fixed-point bounds for the two possible affine controls. The same
test chooses both ends of an affine function. -/
namespace TreeAudit.GridMass
open Finset hiding val
open Route Refined FixedLine PsiFixed FeeFixed

def cut (Q D z den : ℕ) := up ((Q+D)*z) den

def scalar (_Q t l i n v : ℕ) (inner : Bool) : ℕ :=
  if inner then up (v * (t-i) * Tag.width n t l) (t-i+1) else v

def points (Q t l i n D z den direct mult : ℕ) (inner : Bool) : Pair :=
  let top := min direct (cut Q D z den)
  let low := if cut Q D z den ≤ direct then up (Q*z) den else top
  pair (scalar Q t l i n (scaledMul Q mult low) inner)
       (scalar Q t l i n (scaledMul Q mult top) inner)

noncomputable section
variable {Q t l i n D z den M R : ℕ} {p : Plan n} {a : Data p}

theorem cut_bound (hQ : 0<Q) (hd : 0<den) :
    (z:ℝ)/den * (1+val Q D) ≤ val Q (cut Q D z den) := by
  refine le_trans ?_ (val_up hQ _ hd)
  rw [Nat.cast_mul,Nat.cast_add]
  unfold val
  have hp : (0:ℝ)<Q := Nat.cast_pos.mpr hQ
  have hdp : (0:ℝ)<den := Nat.cast_pos.mpr hd
  apply le_of_eq
  field_simp;ring

theorem cut_low (hQ : 0<Q) (hd : 0<den) :
    (z:ℝ)/den ≤ val Q (up (Q*z) den) := by
  refine le_trans ?_ (val_up hQ _ hd)
  rw [Nat.cast_mul]
  have hp : (0:ℝ)<Q := Nat.cast_pos.mpr hQ
  exact le_of_eq (by field_simp;ring)

theorem scalar_bound (hQ : 0<Q) {r : ℝ} (h : 0 ≤ r)
    (m : ((t-i+1:ℕ):ℝ) * Route.scale p i (t-i) ≤ val Q M)
    (b : r ≤ val Q R) (inner : Bool) :
    mass p t l i inner * r ≤ val Q (scalar Q t l i n (scaledMul Q M R) inner) := by
  have m' := (mul_le_mul m b h (val_nn _ _)).trans (scaledMul_bound hQ M R)
  cases inner
  · simpa only [mass,N,scalar,Bool.false_eq_true,if_false] using m'
  · let w := (t-i)*Tag.width n t l
    have n0 := Nat.cast_nonneg (α:=ℝ) w
    have v0 : 0 < ((t-i+1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    apply le_trans _ (val_up hQ _ (show 0 < t-i+1 by omega))
    simp only [mass,N,if_true,Nat.cast_mul]
    rw [div_right_comm, le_div_iff₀ v0]
    have u := mul_le_mul_of_nonneg_left m' n0
    unfold w val at u
    rw [Nat.cast_mul] at u
    simp only [div_eq_mul_inv] at u ⊢
    linarith only [u]

theorem points_bound (hQ : 0<Q) (hd : 0<den) {direct : ℕ}
    (d : a.D i=val Q D)
    (m : ((t-i+1:ℕ):ℝ) * Route.scale p i (t-i) ≤ val Q M)
    (b : PrefixBridge.productCap n p.stop a.ell i (rank t l - i) ≤ val Q direct)
    (inner : Bool) :
    weightBound a t l i inner ((z:ℝ)/den)
      (line Q (points Q t l i n D z den direct M inner)) := by
  unfold points
  dsimp only
  split
  · rename_i h
    rw [min_eq_right h]
    right
    constructor
    · exact scalar_bound hQ (by positivity) m (cut_low hQ hd) _
    · rw [d]
      let B := (z:ℝ)/den*(1+val Q D)
      have nn : 0 ≤ B := mul_nonneg (by positivity)
        (add_nonneg zero_le_one (val_nn _ _))
      exact (scalar_bound hQ nn m (cut_bound hQ hd) _).trans
        (val_mono Q (le_max_right _ _))
  · rename_i h
    rw [min_eq_left (le_of_not_ge h)]
    left
    have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (N n t l i inner))
      (scale_nn p i (t-i))
    exact (mul_le_mul_of_nonneg_left b nn).trans
      (scalar_bound hQ (val_nn _ _) m le_rfl _)
end
end TreeAudit.GridMass

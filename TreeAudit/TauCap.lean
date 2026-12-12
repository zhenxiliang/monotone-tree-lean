import TreeAudit.TauGrid
import TreeAudit.GridVerify

/-! Integer bounds for the multistep comparison. Only the lower endpoint
of the second parameter is needed for the path estimate. -/
namespace TreeAudit.TauCalc
open Finset hiding val
open PsiFixed FeeFixed FixedLine Refined Route GridCalc

def growth (Q n L e : ℕ) : ℕ → ℕ
  | 0 => Q
  | v+1 =>
    let g := n-(e-(v+1))
    up (growth Q n L e v * (g+L)) g

def endpoint (Q n L i e low den : ℕ) : ℕ :=
  up (growth Q n L e (e-i)*(den-low) + Q*low) den

def adjusted (w : Inputs) (L low den : ℕ) : Inputs :=
  {w with direct := fun i =>
                         min (w.direct i) (endpoint w.Q w.n L i (rank w.t w.l) low den)}

noncomputable section
variable {Q n L e i low den t l z D M : ℕ} {p : Plan n} {a : Data p}

theorem growth_bound (hQ : 0 < Q) (he : e ≤ n) (hi : i ≤ e) :
    Tau.factor n L i e ≤ val Q (growth Q n L e (e-i)) := by
  induction hi using Nat.decreasingInduction with
  | self => simp [Tau.factor,growth,val_eq Q hQ]
  | of_succ i hi ih =>
    have hg : 0 < n-i := by omega
    have pg : (0:ℝ) < (n-i:ℕ) := Nat.cast_pos.mpr hg
    have pq := (Nat.cast_pos.mpr hQ : (0:ℝ) < Q)
    have fe : Tau.factor n L i e = (1+(L:ℝ)/(n-i:ℕ))*Tau.factor n L (i+1) e :=
      prod_eq_prod_Ico_succ_bot hi _
    rw [fe,show e-i=e-(i+1)+1 by omega,growth]
    rw [show e-(e-(i+1)+1)=i by omega]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    apply le_trans _ (val_up hQ _ hg)
    unfold val
    push_cast
    exact le_of_eq (by field_simp; ring)

theorem endpoint_bound (hQ : 0 < Q) (he : e ≤ n) (hi : i ≤ e)
    (hd : 0 < den) (hl : low ≤ den) :
    1 + (Tau.factor n L i e - 1) * (1-(low:ℝ)/den) ≤
      val Q (endpoint Q n L i e low den) := by
  have r := growth_bound (L:=L) hQ he hi
  have pd := (Nat.cast_pos.mpr hd : (0:ℝ)<den)
  have pq := (Nat.cast_pos.mpr hQ : (0:ℝ)<Q)
  have nn : 0 ≤ 1-(low:ℝ)/den :=
    sub_nonneg.mpr ((div_le_one pd).mpr (by exact_mod_cast hl))
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub r le_rfl) nn)).trans ?_
  unfold endpoint
  apply le_trans _ (val_up hQ _ hd)
  unfold val
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_mul]
  exact le_of_eq (by field_simp;ring)

open GridMass in
theorem points_bound (hQ : 0<Q) (hd : 0<den) {direct : ℕ}
    (d : a.D i=val Q D)
    (m : ((t-i+1:ℕ):ℝ) * Route.scale p i (t-i) ≤ val Q M)
    (b : PrefixBridge.productCap n p.stop a.ell i (rank t l - i) ≤ val Q direct)
    (he : rank t l ≤ n) (hi : i ≤ t) (hl : low ≤ den)
    (inner : Bool) :
    Tau.bound a t l i inner ((z:ℝ)/den) ((low:ℝ)/den)
      (line Q (points Q t l i n D z den
        (min direct (endpoint Q n a.ell i (rank t l) low den)) M inner)) := by
  rcases le_total direct (endpoint Q n a.ell i (rank t l) low den) with h|h
  · rw [min_eq_left h]
    exact Or.inr (GridMass.points_bound hQ hd d m b inner)
  rw [min_eq_right h]
  unfold points
  dsimp only
  split
  · rename_i hcut
    rw [min_eq_right hcut]
    right;right
    constructor
    · exact scalar_bound hQ (by positivity) m (cut_low hQ hd) _
    · rw [d]
      have nn : 0 ≤ (z:ℝ)/den*(1+val Q D) :=
        mul_nonneg (by positivity) (add_nonneg zero_le_one (val_nn _ _))
      exact (scalar_bound hQ nn m (cut_bound hQ hd) _).trans
        (val_mono Q (le_max_right _ _))
  · rename_i hcut
    rw [min_eq_left (le_of_not_ge hcut)]
    left
    have nn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (N n t l i inner))
      (scale_nn p i (t-i))
    have hr : i ≤ rank t l := hi.trans (Nat.le_add_right _ _)
    exact (mul_le_mul_of_nonneg_left (endpoint_bound (L:=a.ell) hQ he hr hd hl) nn).trans
      (scalar_bound hQ (val_nn _ _) m le_rfl _)
end
end TreeAudit.TauCalc

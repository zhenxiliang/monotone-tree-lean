import TreeAudit.Refined
import TreeAudit.FeeFixed

/-! Fixed-point affine-line algebra. Both coordinates are upper bounds
and low ≤ high is enforced by construction, even for an empty interval. -/
namespace TreeAudit.FixedLine
open PsiFixed FeeFixed Refined PrefixBridge
variable {Q v : ℕ}

structure Pair where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi

def pair (u w : ℕ) : Pair := ⟨u,max u w,le_max_left _ _⟩
def const (a : ℕ) : Pair := ⟨a,a,le_refl a⟩

def inter (Q r : ℕ) (a : Pair) : Pair :=
  if r<Q then pair a.lo (a.lo + up ((a.hi-a.lo)*r) Q) else const a.hi

def both (v a : ℕ) (b : Pair) : Pair :=
  pair (up (a+(v-1)*b.lo) v) (up (a+(v-1)*b.hi) v)

def raised (Q k : ℕ) (u m : Pair) (flat : Bool) : Pair :=
  let hi := poly Q u.hi m.hi k
  if flat then const hi else pair (poly Q u.lo m.lo k) hi

noncomputable section

theorem val_mono {m n : ℕ} (Q : ℕ) (h : m ≤ n) : val Q m ≤ val Q n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem val_eq (Q : ℕ) (h : 0<Q) : val Q Q = 1 :=
  div_self (Nat.cast_pos.mpr h).ne'

theorem val_mul (Q v a : ℕ) : val Q (v*a) = v*val Q a := by
  unfold val; rw [Nat.cast_mul,mul_div_assoc]

def line (Q : ℕ) (a : Pair) : Line :=
  ⟨val Q a.lo,val Q a.hi,val_nn _ _,val_mono Q a.ordered⟩

theorem inter_le (hQ : 0<Q) (r : ℕ) (a : Pair) :
    lowerAt (val Q r) (line Q a).lo (line Q a).hi ≤ (line Q (inter Q r a)).lo ∧
    upperAt (val Q r) (line Q a).lo (line Q a).hi ≤ (line Q (inter Q r a)).hi := by
  have equiv : val Q r < 1 ↔ r < Q := by
    unfold val; rw [div_lt_one (Nat.cast_pos.mpr hQ),Nat.cast_lt]
  unfold lowerAt upperAt inter
  rw [if_congr equiv rfl rfl,if_congr equiv rfl rfl]
  split
  · refine ⟨le_rfl,?_⟩
    change Branch.mix (val Q r) (val Q a.lo) (val Q a.hi) ≤
      val Q (max _ _)
    apply le_trans _ (val_mono Q (le_max_right _ _))
    rw [val_add,show up ((a.hi-a.lo)*r) Q=scaledMul Q (a.hi-a.lo) r from rfl]
    refine le_trans ?_ (add_le_add_left (scaledMul_bound hQ _ _) _)
    rw [val_sub Q a.ordered];unfold Branch.mix;exact le_of_eq (by ring)
  · exact ⟨le_rfl,le_rfl⟩

theorem both_aux (Q a b : ℕ) (hv : 0<v) :
    val Q a + ((v-1:ℕ):ℝ)*val Q b ≤ (v:ℝ)*val Q (up (a+(v-1)*b) v) := by
  rw [← val_mul,← val_add,← val_mul,Nat.mul_comm v]
  exact val_mono Q (up_nat _ hv)

theorem both_le (hQ : 0<Q) (r : ℕ) (hv : 0<v) (a b : Pair) :
    (line Q a).hi + ((v-1:ℕ):ℝ) * lowerAt (val Q r) (line Q b).lo (line Q b).hi ≤
      (v:ℝ)*(line Q (both v a.hi (inter Q r b))).lo ∧
    (line Q a).hi + ((v-1:ℕ):ℝ) * upperAt (val Q r) (line Q b).lo (line Q b).hi ≤
      (v:ℝ)*(line Q (both v a.hi (inter Q r b))).hi := by
  have z := inter_le hQ r b
  have nn := Nat.cast_nonneg (α:=ℝ) (v-1)
  refine ⟨(add_le_add_left (mul_le_mul_of_nonneg_left z.1 nn) _).trans
    (both_aux Q a.hi _ hv),?_⟩
  apply (add_le_add_left (mul_le_mul_of_nonneg_left z.2 nn) _).trans
  exact (both_aux Q a.hi (inter Q r b).hi hv).trans
    (mul_le_mul_of_nonneg_left (val_mono Q (le_max_right _ _)) (Nat.cast_nonneg _))

theorem raise_le (hQ : 0<Q) {k : ℕ} (hk : 0<k) (a m : Pair) (flat : Bool) :
    Branch.psi k (line Q a).lo (line Q m).lo ≤ (line Q (raised Q k a m flat)).lo ∧
    Branch.psi k (line Q a).hi (line Q m).hi ≤ (line Q (raised Q k a m flat)).hi := by
  have p (x y : ℕ) : Branch.psi k (val Q x) (val Q y) ≤ val Q (poly Q x y k) :=
    poly_bound hQ hk (val_nn _ _) (val_nn _ _) le_rfl le_rfl
  cases flat
  · exact ⟨p _ _, (p _ _).trans (val_mono Q (le_max_right _ _))⟩
  · exact ⟨(Branch.psi_mono k (line Q a).nonneg (line Q m).nonneg
      (line Q a).mono (line Q m).mono).trans (p _ _),p _ _⟩

end
end TreeAudit.FixedLine

import TreeAudit.GridMass

/-! Natural-number transfer along one bin. The parameter inputs only
depend on t,i,l and never on a subset of the coordinate space. -/
namespace TreeAudit.GridCalc
open Finset hiding val
open PsiFixed FeeFixed FixedLine Refined Route

structure Inputs where
  Q : ℕ
  n : ℕ
  j : ℕ
  t : ℕ
  l : ℕ
  U : ℕ
  D : ℕ → ℕ
  mult : ℕ → ℕ
  direct : ℕ → ℕ
  blend : ℕ → ℕ → ℕ

namespace Inputs
variable (w : Inputs)

def clip (i : ℕ) (c : Bool) : ℕ :=
  if i ≤ w.j+14 then w.blend i (if c then w.t-i-1 else w.t-i) else w.Q

def argument (i : ℕ) (prev : Bool → Pair) (c : Bool) : Pair :=
  let a := inter w.Q (w.clip i c) (prev c)
  if c then both (w.t-i) (prev false).hi a else a

def control (z den i : ℕ) (c : Bool) : Pair :=
  GridMass.points w.Q w.t w.l i w.n (w.D i) z den (w.direct i) (w.mult i) c

def forward (z den : ℕ) : ℕ → Bool → Pair
  | 0, _ => const w.U
  | v+1,c =>
    let i := w.t-(v+1)
    raised w.Q (K w.n w.t w.l i c)
      (w.argument i (forward z den v) c) (w.control z den i c)
      (decide (w.j+14 < i))

def valueAt (z den i : ℕ) := w.forward z den (w.t-i)
def argAt (z den i : ℕ) := w.argument i (w.valueAt z den (i+1))

def cost (z den : ℕ) :=
  let a := w.argAt z den w.j
  if w.l=1 then (a false).hi else max (a false).hi (a true).hi

def accepts (lo z den P : ℕ) : Bool :=
  decide ((den-lo)*w.cost z den ≤ P*den)

noncomputable section
variable {N : ℕ} {p : Plan N} {a : Data p}

structure Valid (w : Inputs) (a : Data p) : Prop where
  sz : w.n=N
  start : w.j=p.start
  hQ : 0 < w.Q
  last : p.start < w.t
  hi : rank w.t w.l ≤ p.stop
  d : ∀ i, p.start < i → i < w.t → a.D i = val w.Q (w.D i)
  mult : ∀ i, p.start < i → i < w.t →
    ((w.t-i+1:ℕ):ℝ) * Route.scale p i (w.t-i) ≤ val w.Q (w.mult i)
  direct : ∀ i, p.start < i → i < w.t →
    PrefixBridge.productCap N p.stop a.ell i (rank w.t w.l-i) ≤ val w.Q (w.direct i)
  blend : ∀ i, p.start ≤ i → i < w.t → ∀ r, 0 < r →
    PrefixBridge.rho N p.stop p.start i r a.D ≤ val w.Q (w.blend i r)

variable {w}
theorem Valid.clip_bound (h : w.Valid a) {i : ℕ} (lo : p.start ≤ i) (hi : i < w.t)
    (c : Bool) (pos : 0 < if c then w.t-i-1 else w.t-i) :
    PrefixBridge.rho N p.stop p.start i (if c then w.t-i-1 else w.t-i) a.D ≤
      val w.Q (w.clip i c) := by
  by_cases test : i ≤ w.j+14
  · rw [clip,if_pos test];exact h.blend _ lo hi _ pos
  · rw [clip,if_neg test,val_eq _ h.hQ];exact min_le_left _ _

theorem forward_eq (w : Inputs) (z den : ℕ) {i : ℕ} (hi : i<w.t) (c : Bool) :
    w.valueAt z den i c = raised w.Q (K w.n w.t w.l i c)
      (w.argAt z den i c) (w.control z den i c) (decide (w.j+14 < i)) := by
  unfold valueAt
  rw [show w.t-i=w.t-(i+1)+1 by omega,forward,show w.t-(w.t-(i+1)+1)=i by omega]
  rfl

def strip (h : w.Valid a) (lo z den : ℕ) (hd : 0 < den) :
    Strip a w.t w.l (val w.Q w.U) where
  left := (lo:ℝ)/den
  right := (z:ℝ)/den
  val i c := line w.Q (w.valueAt z den i c)
  arg i c := line w.Q (w.argAt z den i c)
  mp i c := line w.Q (w.control z den i c)
  blend i c := val w.Q (w.clip i c)
  last := by
    simp [valueAt,forward,line,const]
  outer := by
    intro i hs ht
    exact ⟨h.clip_bound hs ht false (Nat.sub_pos_of_lt ht),inter_le h.hQ _ _⟩
  inner := by
    intro _ i hs ht
    exact ⟨fun hit => h.clip_bound hs ht true (show 0 < w.t-i-1 by omega),
      both_le h.hQ _ (Nat.sub_pos_of_lt ht) _ _⟩
  step := by
    intro i hs ht c _
    rw [forward_eq w z den ht]
    have hm := GridMass.points_bound (i:=i) (t:=w.t) (l:=w.l) (z:=z) h.hQ hd
      (h.d i hs ht) (h.mult i hs ht) (h.direct i hs ht) c
    have hk : 0 < K w.n w.t w.l i c := by unfold K;split <;> omega
    refine ⟨?_,?_⟩
    · unfold control
      rw [h.sz]
      exact hm
    · have hke : K N w.t w.l i c = K w.n w.t w.l i c := by rw [h.sz]
      rw [hke]
      exact raise_le h.hQ hk _ _ _

theorem first_cost (h : w.Valid a) (lo z den : ℕ) (hd : 0<den) :
    (strip h lo z den hd).first = val w.Q (w.cost z den) := by
  unfold Strip.first cost
  simp only [strip,line,h.start]
  split
  · rfl
  · rcases le_total (w.argAt z den p.start false).hi (w.argAt z den p.start true).hi with e|e
    · rw [max_eq_right e,max_eq_right (val_mono w.Q e)]
    · rw [max_eq_left e,max_eq_left (val_mono w.Q e)]

theorem fee (h : w.Valid a) {lo z den P : ℕ} (hd : 0<den)
    (check : w.accepts lo z den P=true) :
    (1-(strip h lo z den hd).left)*(strip h lo z den hd).first ≤ val w.Q P := by
  have e : (↑(den-lo:ℕ):ℝ) * (w.cost z den:ℝ) ≤ P*(den:ℝ) :=
    by exact_mod_cast (of_decide_eq_true check : (den-lo)*w.cost z den ≤ P*den)
  rw [first_cost]
  change (1-(lo:ℝ)/den)*val w.Q (w.cost z den) ≤ _
  have hq : 0 < (w.Q:ℝ) := Nat.cast_pos.mpr h.hQ
  have hd' : 0 < (den:ℝ) := Nat.cast_pos.mpr hd
  by_cases le : lo ≤ den
  · rw [Nat.cast_sub le] at e
    unfold val
    field_simp
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hd').mpr e) hq.le
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((one_le_div hd').mpr (by exact_mod_cast (le_of_not_ge le))))
      (val_nn _ _)).trans (val_nn _ _)

end
end Inputs
end TreeAudit.GridCalc

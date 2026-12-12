import TreeAudit.TauCap
namespace TreeAudit.TauCalc
open Finset hiding val
open PsiFixed FeeFixed FixedLine Route GridCalc GridCalc.Inputs
open Refined (Data K rank)
open Tau (Strip)

structure Cell where
  left : ℕ
  right : ℕ
  low : ℕ
  high : ℕ

def cost (w : Inputs) (L den : ℕ) (c : Cell) :=
  (adjusted w L c.low den).cost c.right den

def check (w : Inputs) (L den : ℕ) (c : Cell) (P : ℕ) :=
  decide (c.low ≤ den ∧ (c.high-c.left)*cost w L den c ≤ P*den)

noncomputable section
variable {N : ℕ} {p : Plan N} {a : Data p} {w : Inputs}
    {den : ℕ}

def strip (h : w.Valid a) (c : Cell) (hd : 0 < den) (hl : c.low ≤ den) :
    Strip a w.t w.l (val w.Q w.U) where
  left := (c.left:ℝ)/den
  right := (c.right:ℝ)/den
  low := (c.low:ℝ)/den
  high := (c.high:ℝ)/den
  val i b := line w.Q ((adjusted w a.ell c.low den).valueAt c.right den i b)
  arg i b := line w.Q ((adjusted w a.ell c.low den).argAt c.right den i b)
  mp i b := line w.Q ((adjusted w a.ell c.low den).control c.right den i b)
  blend i b := val w.Q (w.clip i b)
  last := by simp [valueAt,adjusted,forward,line,const]
  outer := by
    intro i hs ht
    exact ⟨h.clip_bound hs ht false (Nat.sub_pos_of_lt ht),inter_le h.hQ _ _⟩
  inner := by
    intro _ i hs ht
    exact ⟨fun hit => h.clip_bound hs ht true (show 0 < w.t-i-1 by omega),
      both_le h.hQ _ (Nat.sub_pos_of_lt ht) _ _⟩
  step := by
    intro i hs ht b _
    let v := adjusted w a.ell c.low den
    rw [forward_eq v c.right den (show i < v.t from ht)]
    have hm := points_bound (i:=i) (t:=w.t) (l:=w.l) (z:=c.right) h.hQ hd
      (h.d i hs ht) (h.mult i hs ht) (h.direct i hs ht)
      (h.hi.trans (Data.stop_lt p).le) ht.le hl b
    have hk : 0 < K w.n w.t w.l i b := by unfold K;split <;> omega
    refine ⟨?_,?_⟩
    · simp only [Inputs.control,adjusted,h.sz]
      exact hm
    · have hke : K N w.t w.l i b = K w.n w.t w.l i b := by rw [h.sz]
      rw [hke]
      exact raise_le h.hQ hk _ _ _

variable (h : w.Valid a) (c : Cell) (hd : 0 < den) (hl : c.low ≤ den)
theorem first_cost : (strip h c hd hl).first = val w.Q (cost w a.ell den c) := by
  let v := adjusted w a.ell c.low den
  unfold Strip.first cost Inputs.cost
  simp only [strip,line]
  change (if w.l = 1 then val w.Q (v.argAt c.right den p.start false).hi else
    max (val w.Q (v.argAt c.right den p.start false).hi)
        (val w.Q (v.argAt c.right den p.start true).hi)) =
    val w.Q (if w.l=1 then (v.argAt c.right den w.j false).hi else
    max (v.argAt c.right den w.j false).hi (v.argAt c.right den w.j true).hi)
  rw [h.start]
  split
  · rfl
  · rcases le_total (v.argAt c.right den p.start false).hi
      (v.argAt c.right den p.start true).hi with e|e
    · rw [max_eq_right e,max_eq_right (val_mono w.Q e)]
    · rw [max_eq_left e,max_eq_left (val_mono w.Q e)]

theorem fee {P : ℕ} (ok : check w a.ell den c P=true) :
    ((strip h c hd hl).high-(strip h c hd hl).left)*(strip h c hd hl).first ≤ val w.Q P := by
  let m := cost w a.ell den c
  have hcost : (c.high-c.left)*m ≤ P*den :=
    (of_decide_eq_true ok : c.low ≤ den ∧ (c.high-c.left)*m ≤ P*den).2
  have e : (↑(c.high-c.left:ℕ):ℝ) * (m:ℝ) ≤ P*(den:ℝ) := by exact_mod_cast hcost
  rw [first_cost]
  change ((c.high:ℝ)/den-(c.left:ℝ)/den)*val w.Q m ≤ _
  have hq : 0 < (w.Q:ℝ) := Nat.cast_pos.mpr h.hQ
  have hd' : 0 < (den:ℝ) := Nat.cast_pos.mpr hd
  by_cases le : c.left ≤ c.high
  · rw [Nat.cast_sub le] at e
    rw [← sub_div]
    unfold val
    rw [div_mul_div_comm,← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hd').mpr e) hq.le
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (le_of_not_ge le)) hd'.le))
      (val_nn _ _)).trans (val_nn _ _)

end
end TreeAudit.TauCalc

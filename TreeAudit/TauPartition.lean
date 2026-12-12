import TreeAudit.TauCell
/-! A sequence of closed rectangles covering 0 < z ≤ τ ≤ 1.
A horizontal move keeps the same τ ceiling. To move up, the preceding
rectangle must reach the diagonal. -/
namespace TreeAudit.TauCalc
open Finset hiding val
open PsiFixed Route GridCalc
open Refined (Data)

structure Partition where
  den : ℕ
  count : ℕ
  cell : ℕ → Cell

def follows (c d : Cell) : Bool :=
  decide ((d.low ≤ c.low ∧ d.high = c.high ∧ d.left ≤ c.right) ∨
    (c.high ≤ c.right ∧ d.low ≤ c.high ∧ d.left = 0))

namespace Partition
variable (q : Partition)
def ok : Bool :=
  decide (0 < q.den ∧ 0 < q.count ∧ (q.cell 0).left=0 ∧ (q.cell 0).low=0 ∧
    q.den ≤ (q.cell (q.count-1)).high ∧
    (q.cell (q.count-1)).high ≤ (q.cell (q.count-1)).right) &&
  HallFixed.all (fun k => follows (q.cell k) (q.cell (k+1))) (q.count-1)

def accepts (w : Inputs) (L P : ℕ) : Bool :=
  q.ok && HallFixed.all (fun j => check w L q.den (q.cell j) P) q.count

noncomputable section
variable {q} {w : Inputs} {P N : ℕ} {p : Plan N} {a : Data p}

theorem cover (hq : q.ok = true) (z r : ℝ) (hz : 0 < z) (hr : z ≤ r) (hu : r ≤ 1) :
    ∃ k : Fin q.count, ((q.cell k).left:ℝ)/q.den ≤ z ∧ z ≤ ((q.cell k).right:ℝ)/q.den ∧
      ((q.cell k).low:ℝ)/q.den ≤ r ∧ r ≤ ((q.cell k).high:ℝ)/q.den := by
  obtain ⟨head,steps⟩ := Bool.and_eq_true _ _ |>.mp hq
  obtain ⟨hd,hn,hl,hw,last,endp⟩ := of_decide_eq_true head
  let f (k : ℕ) := (k:ℝ)/q.den
  have mon : Monotone f := fun i j hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)
  have zero : f 0 ≤ z := by simpa [f] using hz.le
  have one : r ≤ f q.den := by simpa [f,(Nat.cast_pos.mpr hd : (0:ℝ)<q.den).ne'] using hu
  by_contra no
  have avoid (k : ℕ) (hk : k < q.count) (lo : f (q.cell k).low ≤ r)
      (start : r ≤ f (q.cell k).high → f (q.cell k).left ≤ z)
      (top : r ≤ f (q.cell k).high) : f (q.cell k).right < z :=
    lt_of_not_ge (fun e => no ⟨⟨k,hk⟩,start top,e,lo,top⟩)
  have next (k : ℕ) (hk : k < q.count) :
      f (q.cell k).low ≤ r ∧ (r ≤ f (q.cell k).high → f (q.cell k).left ≤ z) := by
    induction k with
    | zero => rw [hl,hw];exact ⟨zero.trans hr,fun _ => zero⟩
    | succ k ih =>
      obtain ⟨lo,start⟩ := ih (by omega)
      have a := HallFixed.all_spec _ _ steps k (by omega)
      unfold follows at a
      rcases of_decide_eq_true a with h|h
      · obtain ⟨x,y,b⟩ := h
        rw [y]
        exact ⟨(mon x).trans lo,fun top =>
          (mon b).trans (avoid k (by omega) lo start top).le⟩
      · obtain ⟨x,y,b⟩ := h
        rw [b]
        exact ⟨(mon y).trans (le_of_not_ge fun top =>
          not_le.mpr (avoid k (by omega) lo start top) (hr.trans (top.trans (mon x)))),fun _ => zero⟩
  obtain ⟨lo,start⟩ := next (q.count-1) (by omega)
  have top := one.trans (mon last)
  exact not_le.mpr (avoid _ (by omega) lo start top) (hr.trans (top.trans (mon endp)))

theorem valid_den (hq : q.ok = true) : 0 < q.den :=
  (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hq).1).1

theorem valid_low {L : ℕ} (ok : q.accepts w L P=true) (k : Fin q.count) :
    (q.cell k).low ≤ q.den := by
  have h := HallFixed.all_spec _ _ (Bool.and_eq_true _ _ |>.mp ok).2 k.val k.isLt
  unfold check at h
  exact (of_decide_eq_true h).1

theorem grid (h : w.Valid a) (ok : q.accepts w a.ell P=true) :
    Nonempty (Tau.Grid a w.t w.l (val w.Q w.U) (val w.Q P)) := by
  obtain ⟨hq,cells⟩ := Bool.and_eq_true _ _ |>.mp ok
  have hd := valid_den hq
  let mesh : Tau.Mesh a w.t w.l := {
    count := q.count
    u := fun _ => val w.Q w.U
    bin := fun k => strip h (q.cell k) hd (valid_low ok k)
    cover := cover hq }
  exact ⟨⟨mesh,fun _ => rfl,val_nn _ _,fun k =>
    fee h (q.cell k) hd (valid_low ok k)
      (HallFixed.all_spec _ _ cells k.val k.isLt)⟩⟩
end
end Partition
end TreeAudit.TauCalc

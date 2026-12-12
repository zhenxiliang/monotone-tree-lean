import TreeAudit.MomentPayment

/-! Terminal rectangles with one cap and one secant comparison per cell. -/
namespace TreeAudit.MomentCheck
open Finset hiding val
open PlanFixed PsiFixed Route TauCalc

structure Last where
  part : TauCalc.Partition
  P : ℕ → ℕ
  B : ℕ → ℕ

def capOK (Q rr den x high y : ℕ) := decide (Q*high ≤ y*den+Q*x ∨
  143*Q*den ≤ 141*y*den+143*x*(Q+rr))

def lastItem (p : Program) (e : ExternalInit p) (q : Last) (rr D J k : ℕ) : Bool :=
  let c := q.part.cell k
  let w := Reverse.fast p e p.stop 0
  decide (c.low ≤ q.part.den) &&
    capOK p.Q rr q.part.den c.left c.high (q.P k) &&
    payment p.Q q.part.den c.right D J (p.mass p.stop 0)
      (TauCalc.cost w p.ell q.part.den c) (q.P k) (q.B k)

noncomputable section
variable {p : Program} {e : ExternalInit p} (hp : p.checked=true) (he : e.ok=true)
  (early : p.start < p.stop) {q : Last} {rr D J : ℕ}

include early in
theorem last_valid (hp : p.checked=true) (he : e.ok=true) :
    (Reverse.fast p e p.stop 0).Valid (e.data hp he) := by
  have hn : p.stop ≤ p.n := by have := (Program.header (Program.validPlan hp)).2.2.1;omega
  rw [Reverse.fast_eq p e _ hn]
  exact GridCalc.valid hp he early le_rfl
    (by
      let P := Program.plan (Program.validPlan hp)
      change 0 ∈ lengths P P.stop
      simp [lengths,P.terminal])

include hp he early in
theorem final_grid
    (delta : (e.data hp he).δ = 83/100)
    (hd : 0 < val p.Q D)
    (cap : ∀ {x high y den : ℕ}, 0<den → capOK p.Q rr den x high y = true →
      Moment.EndCap (e.data hp he) (27/8) ((x:ℝ)/den) ((high:ℝ)/den) (val p.Q y))
    (hq : q.part.ok = true)
    (h : ∀ k, k < q.part.count → lastItem p e q rr D J k = true) :
    ∃ mesh : Tau.Mesh (e.data hp he) p.stop 0,
      (∀ k, val p.Q (p.moment p.stop 0) ≤ mesh.u k) ∧
      ∀ k, Moment.EndPay (e.data hp he) (27/8) (val p.Q D) (val p.Q J)
        (val p.Q (p.mass p.stop 0)) (mesh.bin k).left (mesh.bin k).right
        (mesh.bin k).high (mesh.bin k).first := by
  have den := Partition.valid_den hq
  have ok (k : Fin q.part.count) := h k k.isLt
  simp only [lastItem,Bool.and_eq_true,decide_eq_true_eq] at ok
  have v := last_valid early hp he
  let m : Tau.Mesh (e.data hp he) p.stop 0 := {
    count := q.part.count
    u := fun _ => val p.Q (p.moment p.stop 0)
    bin := fun k => TauCalc.strip v (q.part.cell k) den (ok k).1.1
    cover := Partition.cover hq }
  refine ⟨m,fun _ => le_rfl,?_⟩
  intro k
  change Fin q.part.count at k
  refine ⟨val p.Q (q.P k),cap den (ok k).1.2,?_⟩
  intro hy
  change 0 < ((q.part.cell k).right:ℝ)/q.part.den ∧
    ((q.part.cell k).right:ℝ)/q.part.den ≤ 1 ∧
    (((q.part.cell k).right:ℝ)/q.part.den/(e.data hp he).δ) *
    Moment.rise (val p.Q (p.mass p.stop 0) *
      (TauCalc.strip v (q.part.cell k) den (ok k).1.1).first)
      (val p.Q (q.P k)) / Moment.tilt (val p.Q D)
        ((e.data hp he).δ * (1/(((q.part.cell k).right:ℝ)/q.part.den)-1)) ≤ val p.Q J
  rw [TauCalc.first_cost,delta]
  exact charge (Program.header (Program.validPlan hp)).1 hd (ok k).2 hy

end
end TreeAudit.MomentCheck

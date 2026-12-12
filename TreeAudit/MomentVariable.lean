import TreeAudit.MomentStart

/-! Sufficient conditions on one nonterminal target. The same input
controls all endpoints of a rectangle, including its boundary. -/
namespace TreeAudit.MomentCheck
open Finset hiding val
open PsiFixed PlanFixed Route TauCalc

structure Page where
  part : TauCalc.Partition
  u : ℕ → ℕ

def args (p : Program) (e : ExternalInit p) (t l u : ℕ) : GridCalc.Inputs :=
  { Reverse.fast p e t l with U := u }

def item (p : Program) (e : ExternalInit p) (t l : ℕ) (q : Page) (k : ℕ) : Bool :=
  starts p t l q.part.den (q.part.cell k).low (q.u k) &&
  TauCalc.check (args p e t l (q.u k)) p.ell q.part.den (q.part.cell k) (p.rate t l)

def passes (p : Program) (e : ExternalInit p) (t l : ℕ) (q : Page) : Bool :=
  q.part.ok && HallFixed.all (item p e t l q) q.part.count

noncomputable section
variable {p : Program} {e : ExternalInit p} {t l : ℕ} {q : Page}

theorem valid (hp : p.checked=true) (he : e.ok=true)
    (hl : p.start < t) (ht : t ≤ p.stop)
    (mem : l ∈ lengths (Program.plan (Program.validPlan hp)) t) (u : ℕ) :
    (args p e t l u).Valid (e.data hp he) := by
  have hn : t ≤ p.n := by have := (Program.header (Program.validPlan hp)).2.2.1;omega
  have a := GridCalc.valid hp he hl ht mem
  rw [args,Reverse.fast_eq _ _ _ hn]
  exact ⟨a.sz,a.start,a.hQ,a.last,a.hi,a.d,a.mult,a.direct,a.blend⟩

theorem grid (hp : p.checked=true) (he : e.ok=true)
    (hl : p.start < t) (ht : t < p.stop)
    (mem : l ∈ lengths (Program.plan (Program.validPlan hp)) t)
    (pass : passes p e t l q = true) :
    Nonempty (Moment.Grid (e.data hp he) t l (val p.Q (p.moment t l)) (val p.Q (p.rate t l))) := by
  obtain ⟨hq,all⟩ := Bool.and_eq_true _ _ |>.mp pass
  have hd := Partition.valid_den hq
  have ok (k : Fin q.part.count) := (Bool.and_eq_true _ _ |>.mp
    (HallFixed.all_spec _ _ all k.val k.isLt : item p e t l q k = true))
  have low (k : Fin q.part.count) : (q.part.cell k).low ≤ q.part.den := by
    have v := (ok k).2
    unfold TauCalc.check at v
    exact (of_decide_eq_true v).1
  let m : Tau.Mesh (e.data hp he) t l := {
    count := q.part.count
    u := fun k => val p.Q (q.u k)
    bin := fun k => TauCalc.strip (valid hp he hl ht.le mem (q.u k))
      (q.part.cell k) hd (low k)
    cover := Partition.cover hq }
  exact ⟨⟨m, fun k => start_valid hp he hl.le ht hd (low k) (ok k).1,
    val_nn _ _,fun k => TauCalc.fee (valid hp he hl ht.le mem (q.u k))
      (q.part.cell k) hd (low k) (ok k).2⟩⟩
end

/-! Combine short independently checked chunks into a full page. -/
def segment (f : ℕ → Bool) (a b : ℕ) : Bool :=
  HallFixed.all (fun k => f (a+k)) (b-a)

theorem span {f : ℕ → Bool} {a b i : ℕ} (ok : segment f a b = true)
    (lo : a ≤ i) (hi : i < b) : f i = true := by
  have h := HallFixed.all_spec _ _ ok (i-a) (by omega)
  simpa only [Nat.add_sub_of_le lo] using h

theorem complete {p : Program} {e : ExternalInit p} {t l : ℕ} {q : Page}
    (hq : q.part.ok = true) (h : ∀ i, i < q.part.count → item p e t l q i = true) :
    passes p e t l q = true :=
  Bool.and_eq_true _ _ |>.mpr ⟨hq,GridCalc.all_of_true h⟩

end TreeAudit.MomentCheck

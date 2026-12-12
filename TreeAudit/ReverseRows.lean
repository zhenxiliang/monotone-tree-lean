import TreeAudit.ReverseProducts
namespace TreeAudit.Reverse
open PlanFixed
open GridCalc (Cuts)
variable {p : Program} {e : ExternalInit p} {c : ℕ → ℕ → Cuts}

def column (p : Program) (e : ExternalInit p) (c : ℕ → ℕ → Cuts) (t l : ℕ) :=
  if p.marked t l then (c t l).test (fast p e t l) (p.rate t l) else true

def row (p : Program) (e : ExternalInit p) (c : ℕ → ℕ → Cuts) (t : ℕ) :=
  HallFixed.all (column p e c t) (p.last t+1)

theorem row_of_columns {t : ℕ}
    (h : ∀ l, l ≤ p.last t → column p e c t l = true) :
    row p e c t = true :=
  GridCalc.all_of_true (fun l hl => h l (Nat.le_of_lt_succ hl))

theorem done (hp : p.checked=true) (he : e.ok=true) (h0 : p.last p.start=0)
    (h1 : p.repair p.start=false) (hm : p.each (p.checkMass e.R0) = true)
    (start : ℕ) (hb : p.start < start)
    (early : ∀ t, p.start ≤ t → t < start → p.last t = 0 ∧ p.repair t=false)
    (pass : ∀ t, start ≤ t → t ≤ p.stop → row p e c t = true) :
    Embeds (p.stop+1) p.n := by
  apply GridCalc.done (c:=c) hp he h0 h1 hm start hb early
  intro t ht hs
  have hn : t ≤ p.n := by have := (Program.header (Program.validPlan hp)).2.2.1;omega
  apply GridCalc.row_of_columns
  intro l hl
  have a := HallFixed.all_spec _ _ (pass t ht hs) l (Nat.lt_succ_of_le hl)
  rwa [column, fast_eq _ _ _ hn] at a

end TreeAudit.Reverse

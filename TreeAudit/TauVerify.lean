import TreeAudit.TauPartition
import TreeAudit.GridParts
open TreeAudit.PlanFixed
open Finset hiding val
open TreeAudit.PsiFixed

namespace TreeAudit.PlanFixed.Program
variable {p : Program}
theorem embed_of_tau (hp : p.checked=true) (e : ExternalInit p) (he : e.ok=true)
    (h0 : p.last p.start=0) (hplain : p.repair p.start=false)
    (hm : p.each (p.checkMass e.R0) = true)
    (grids : ∀ t ∈ Icc p.start p.stop, ∀ l ∈ Route.lengths (plan (validPlan hp)) t,
      Nonempty (Tau.Grid (e.data hp he) t l (val p.Q (p.moment t l)) (val p.Q (p.rate t l)))) :
    Embeds (p.stop+1) p.n :=
  Tau.criterion (e.data hp he) (fees hp) (SpectralFixed.widths p.start e.q)
    (e.widths_ok he) (e.space he) (e.initial hp he) (start_empty hp h0 hplain) (e.cost_bound hp he)
    (fun t l => val p.Q (p.rate t l)) grids (actual_budget hp hm)

end TreeAudit.PlanFixed.Program

namespace TreeAudit.TauCalc
def tests (p : Program) (e : ExternalInit p) (c : ℕ → ℕ → Partition) (t l : ℕ) : Bool :=
  (c t l).accepts (GridCalc.args p e t l) p.ell (p.rate t l)

def row (p : Program) (e : ExternalInit p) (c : ℕ → ℕ → Partition) (t : ℕ) : Bool :=
  if t < p.start then true else
  HallFixed.all (fun l => if p.marked t l then tests p e c t l else true) (p.last t + 1)

theorem row_sound {p : Program} {e : ExternalInit p} {c : ℕ → ℕ → Partition}
    (hp : p.checked=true) {t : ℕ} (hl : p.start ≤ t) (ht : t ≤ p.stop)
    (hr : row p e c t = true)
    (l : ℕ) (hm : l ∈ Route.lengths (Program.plan (Program.validPlan hp)) t) :
    tests p e c t l = true := by
  rw [row,if_neg (not_lt.mpr hl)] at hr
  have he := HallFixed.all_spec _ _ hr l (Nat.lt_succ_of_le
    (Program.length_bound (Program.validPlan hp) hl ht hm))
  rwa [if_pos ((Program.marked_iff (Program.validPlan hp) hl ht).mp hm)] at he

theorem done {p : Program} {e : ExternalInit p} {c : ℕ → ℕ → Partition}
    (hp : p.checked=true) (he : e.ok=true) (h0 : p.last p.start=0)
    (h1 : p.repair p.start=false) (hm : p.each (p.checkMass e.R0) = true)
    (start : ℕ) (hb : p.start < start)
    (early : ∀ t, p.start ≤ t → t < start → p.last t = 0 ∧ p.repair t=false)
    (pass : ∀ t, start ≤ t → t ≤ p.stop → row p e c t = true) :
    Embeds (p.stop+1) p.n := by
  apply Program.embed_of_tau hp e he h0 h1 hm
  intro t ht l hmem
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ht
  rcases lt_or_ge t start with left|right
  · obtain ⟨hz,hf⟩ := early t lo left
    have hx := (Program.marked_iff (Program.validPlan hp) lo hi).mp hmem
    rw [Program.marked,hf,hz] at hx
    split at hx
    · contradiction
    · rw [decide_eq_true_eq] at hx;omega
  · exact Partition.grid (GridCalc.valid hp he (hb.trans_le right) hi hmem)
      (row_sound hp lo hi (pass t right hi) l hmem)
def column (p : PlanFixed.Program) (e : PlanFixed.ExternalInit p)
    (c : ℕ → ℕ → Partition) (t l : ℕ) : Bool :=
  if p.marked t l then tests p e c t l else true

theorem row_of_columns {p : PlanFixed.Program} {e : PlanFixed.ExternalInit p}
    {c : ℕ → ℕ → Partition} {t : ℕ}
    (h : ∀ l, l ≤ p.last t → column p e c t l = true) :
    row p e c t = true := by
  unfold row
  split
  · rfl
  · exact GridCalc.all_of_true (fun l hl => h l (Nat.le_of_lt_succ hl))

end TreeAudit.TauCalc

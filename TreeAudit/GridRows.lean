import TreeAudit.GridVerify
open TreeAudit.PlanFixed
namespace TreeAudit.GridCalc

def row (p : Program) (e : ExternalInit p) (c : ℕ → ℕ → Cuts) (t : ℕ) : Bool :=
  if t < p.start then true else
  HallFixed.all (fun l => if p.marked t l then tests p e c t l else true) (p.last t + 1)

theorem row_sound {p : Program} {e : ExternalInit p} {c : ℕ → ℕ → Cuts}
    (hp : p.checked=true) {t : ℕ} (hl : p.start ≤ t) (ht : t ≤ p.stop)
    (hr : row p e c t = true)
    (l : ℕ) (hm : l ∈ Route.lengths (Program.plan (Program.validPlan hp)) t) :
    tests p e c t l = true := by
  rw [row,if_neg (not_lt.mpr hl)] at hr
  have he := HallFixed.all_spec _ _ hr l (Nat.lt_succ_of_le
    (Program.length_bound (Program.validPlan hp) hl ht hm))
  rwa [if_pos ((Program.marked_iff (Program.validPlan hp) hl ht).mp hm)] at he

theorem done {p : Program} {e : ExternalInit p} {c : ℕ → ℕ → Cuts}
    (hp : p.checked=true) (he : e.ok=true) (h0 : p.last p.start=0)
    (h1 : p.repair p.start=false) (hm : p.each (p.checkMass e.R0) = true)
    (start : ℕ) (hb : p.start < start)
    (early : ∀ t, p.start ≤ t → t < start → p.last t = 0 ∧ p.repair t=false)
    (pass : ∀ t, start ≤ t → t ≤ p.stop → row p e c t = true) :
    Embeds (p.stop+1) p.n := by
  apply Program.embed_of_grids hp e he h0 h1 hm
  intro t ht l hmem
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp ht
  rcases lt_or_ge t start with left|right
  · obtain ⟨hz,hf⟩ := early t lo left
    have hx := (Program.marked_iff (Program.validPlan hp) lo hi).mp hmem
    rw [Program.marked,hf,hz] at hx
    split at hx
    · contradiction
    · rw [decide_eq_true_eq] at hx;omega
  · exact accepted (valid hp he (hb.trans_le right) hi hmem)
      (row_sound hp lo hi (pass t right hi) l hmem)
end TreeAudit.GridCalc

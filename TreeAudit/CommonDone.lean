import TreeAudit.CommonGrid

namespace TreeAudit.CommonBand
open Finset hiding val
open PlanFixed Route
variable {p : Program} {e : ExternalInit p} {c : ℕ → ℕ → GridCalc.Cuts}

theorem done (hp : p.checked = true) (he : e.ok = true)
    (h0 : p.last p.start = 0) (h1 : p.repair p.start = false)
    (hm : p.each (p.checkMass e.R0) = true) (T U F : ℕ)
    (ok : check p e T U F = true)
    (later : ∀ t, T+1 ≤ t → t ≤ p.stop → Reverse.row p e c t = true) :
    Embeds (p.stop+1) p.n := by
  apply Program.embed_of_grids hp e he h0 h1 hm
  intro t ht l mem
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  have lt : p.start < t := by
    rcases lo.eq_or_lt with h|h
    · subst t
      rw [Program.start_empty hp h0 h1] at mem
      simp at mem
    exact h
  rcases le_or_gt t T with earlyT|late
  · exact early hp he ok lt earlyT mem
  have hn : t ≤ p.n := by have := (Program.header (Program.validPlan hp)).2.2.1;omega
  have hm' := (Program.marked_iff (Program.validPlan hp) lo hi).mp mem
  have hl := Program.length_bound (Program.validPlan hp) lo hi mem
  have h := HallFixed.all_spec _ _ (later t late hi) l (Nat.lt_succ_of_le hl)
  rw [Reverse.column, if_pos hm', Reverse.fast_eq _ _ _ hn] at h
  exact GridCalc.accepted (GridCalc.valid hp he lt hi mem) h

end TreeAudit.CommonBand

import TreeAudit.GridRows
/-! A row of many column targets may be verified in several independent
    files; recombine the per-column comparisons by a finite induction. -/
namespace TreeAudit.GridCalc

theorem all_of_true {p : ℕ → Bool} {k : ℕ} (h : ∀ l, l<k → p l = true) :
    HallFixed.all p k = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [HallFixed.all,Bool.and_eq_true]
    exact ⟨ih (fun l hl => h l (by omega)),h k (Nat.lt_succ_self k)⟩

def column (p : PlanFixed.Program) (e : PlanFixed.ExternalInit p)
    (c : ℕ → ℕ → Cuts) (t l : ℕ) : Bool :=
  if p.marked t l then tests p e c t l else true

theorem row_of_columns {p : PlanFixed.Program} {e : PlanFixed.ExternalInit p}
    {c : ℕ → ℕ → Cuts} {t : ℕ}
    (h : ∀ l, l ≤ p.last t → column p e c t l = true) :
    row p e c t = true := by
  unfold row
  split
  · rfl
  · exact all_of_true (fun l hl => h l (Nat.le_of_lt_succ hl))

end TreeAudit.GridCalc

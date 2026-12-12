import TreeAudit.LargeDepth
import TreeAudit.DResidual

/-!
The infinite portion is unconditional.  Below it, increments of three
dimensions in two depth steps require no independent certificate: append
the verified two-level, three-coordinate tree.
-/
namespace TreeAudit
namespace Window
def known (d : ℕ) : Prop :=
  (1 ≤ d ∧ d ≤ 49) ∨ d ∈ ([51,52,54,55,57,58,61,62,64,67,77] : List ℕ) ∨ 12700 ≤ d

def pending (d : ℕ) : Prop :=
  50 ≤ d ∧ d < 12700 ∧
  d ∉ ([51,52,54,55,57,58,61,62,64,67,77] : List ℕ) ∧
  threshold d < threshold (d-2) + 3

theorem covered {d : ℕ} (h : known d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  rcases h with ⟨a,b⟩|hs|hh
  · exact T16Range.through49 d a b
  · exact T16Range.further d hs
  · exact large_one_extra d hh

theorem shift2 (d : ℕ) (hd : 2 ≤ d) :
    dimension d ≤ dimension (d-2) + 3 := by
  have t := Join.dimension_add_le (d-2) 2
  rwa [Nat.sub_add_cancel hd,Small.D2] at t

theorem suffice (h : ∀ d, pending d → dimension d ≤ threshold d+1) : OneExtra := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro pos
    by_cases done : known d
    · exact (covered done).2
    have a : 50 ≤ d := Nat.le_of_not_gt fun lt => done (Or.inl ⟨pos,by omega⟩)
    have b : d < 12700 := lt_of_not_ge fun ge => done (Or.inr (Or.inr ge))
    by_cases cost : threshold d < threshold (d-2)+3
    · exact h d ⟨a,b,fun mem => done (Or.inr (Or.inl mem)),cost⟩
    have hit := ih (d-2) (by omega) (by omega)
    exact (shift2 d (by omega)).trans (by omega)

theorem equivalence :
    OneExtra ↔ (∀ d, pending d → dimension d ≤ threshold d+1) :=
  ⟨fun whole d h => whole d (by have := h.1;omega),suffice⟩

end Window

theorem verified_ranges (d : ℕ)
    (hd : (1 ≤ d ∧ d ≤ 49) ∨
      d ∈ ([51,52,54,55,57,58,61,62,64,67,77] : List ℕ) ∨ 12700 ≤ d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 :=
  Window.covered hd
end TreeAudit

import TreeAudit.Peaks
import TreeAudit.HallFixed
import TreeAudit.Original

/-! Certify that a finite set of depth proofs suffices for an entire
interval. Neither its order nor any external count is trusted. -/
namespace TreeAudit.Coverage
open Peaks

def AllProved (D : List ℕ) : Prop :=
  ∀ d ∈ D, dimension d ≤ threshold d + 1

def sweep (D : List ℕ) (a b : ℕ) : Bool :=
  HallFixed.all (fun d => decide (a ≤ d → jump d = true → d ∈ D)) b

theorem interval {a b : ℕ} {D : List ℕ}
    (top : dimension b ≤ threshold b + 1) (cert : AllProved D)
    (ok : sweep D a b = true) (d : ℕ) (lo : a ≤ d) (hi : d ≤ b) :
    dimension d ≤ threshold d + 1 := by
  apply descend top _ d lo hi
  intro i ia ib jm
  exact cert i (of_decide_eq_true (HallFixed.all_spec _ _ ok i ib) ia jm)

theorem lower_cutoff {a b : ℕ} {D : List ℕ}
    (upper : ∀ d, b ≤ d → dimension d ≤ threshold d + 1) (cert : AllProved D)
    (ok : sweep D a b = true) (d : ℕ) (hd : a ≤ d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  refine ⟨lower_bound _,?_⟩
  rcases le_total b d with h|h
  · exact upper _ h
  · exact interval (upper _ le_rfl) cert ok d hd h

theorem complete {a b : ℕ} {D : List ℕ}
    (small : ∀ d, 0 < d → d < a → dimension d ≤ threshold d + 1)
    (upper : ∀ d, b ≤ d → dimension d ≤ threshold d + 1)
    (cert : AllProved D) (ok : sweep D a b = true) : OneExtra := by
  intro d pos
  rcases lt_or_ge d a with h|h
  · exact small _ pos h
  · exact (lower_cutoff upper cert ok d h).2

theorem strings {d n : ℕ} (bound : dimension d ≤ threshold d + 1)
    (hdn : d ≤ n) (cap : 2^d ≤ ∑ k ∈ Finset.Icc d n, Nat.choose n k) :
    Original.MonotoneEmbedding d (n+1) := by
  have h : threshold d ≤ n := Asymptotic.threshold_min hdn cap
  exact Original.from_labels (Original.extend (dimension_spec d) (by omega))

end TreeAudit.Coverage

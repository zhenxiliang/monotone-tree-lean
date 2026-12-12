import TreeAudit.BatchCalc
import TreeAudit.BlockBounds

/-! The scalar certificate for all layers of one depth. The terminal
depth equals h+1. All checks are on integers. -/
namespace TreeAudit.Batch.Recipe
open TreeAudit.HallFixed TreeAudit.LogFixed TreeAudit.BlockBounds
variable (r : Recipe)

def shape : Bool :=
  decide (375 ≤ r.n ∧ 229*r.n ≤ 1000*r.g ∧ r.start ≤ r.T ∧
    2*r.j ≤ r.start ∧ 3*r.L ≤ r.g ∧ 0 < r.Q ∧ 0<r.delta ∧
    1000 ≤ r.K ∧ r.K * bin r.n (r.h+1) ≤ 1000 * tail r.n (r.h+1) ∧
    15*r.Q ≤ r.amount r.h*r.n ∧ 220*r.Q ≤ r.amount r.T ∧
    0<r.P ∧ r.U ≤ 1000 ∧ r.P*r.n ≤ 1000*r.h ∧ 1000*r.h ≤ r.U*r.n ∧
    total (fun i => 2^(r.q i)) r.j ≤ r.n)

def widthsOK := HallFixed.all (fun i => decide (0 < r.q i ∧ r.q i ≤ i+1)) r.j

def cover : Bool :=
  decide ((r.start+1-r.j)*2^(r.start-r.j)*bin (r.n-r.j) (r.T-r.j) ≤
    (r.T+1-r.j)*2^(r.T-r.j)*bin (r.n-r.j) (r.start-r.j))

def brackets : Bool :=
  decide (tail (r.n-2) (r.h+1) < 2^(r.h+1) ∧ 2^(r.h+1) ≤ tail (r.n-1) (r.h+1))

def ready (d : ℕ) : Bool :=
  decide (r.h+1=d) && r.shape && r.widthsOK && r.cover && r.brackets &&
  PackedScore.test 1000000000 r.P r.U r.n r.j r.L r.D r.q &&
  HallFixed.all (fun i => decide (0 < r.amount (r.h-i)) && r.pays (r.h-i)) 8

def batch (d : ℕ) : List Recipe → Bool
  | [] => true
  | h :: t => h.ready d && batch (d+1) t

theorem from_batch {d i : ℕ} {l : List Recipe} (h : batch i l = true)
    (hl : i ≤ d) (hu : d < i+l.length) : ∃ r, Recipe.ready r d = true := by
  induction l generalizing i with
  | nil => simp at hu;omega
  | cons r s ih =>
    rw [batch,Bool.and_eq_true] at h
    rcases hl.eq_or_lt with rfl|lt
    · exact ⟨r,h.1⟩
    · exact ih h.2 lt (by simp at hu;omega)
end TreeAudit.Batch.Recipe

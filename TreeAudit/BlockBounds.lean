import TreeAudit.Cutoffs
import TreeAudit.HallFixed

/-! Exact tests for use of a single set of analytic parameters on a
finite interval. The only input to each row is the proposed dimension. -/
namespace TreeAudit.BlockBounds
open Finset
variable {d n : ℕ}

def tail (n d : ℕ) : ℕ := HallFixed.b true n (n-d+1)

theorem tail_eq (hd : d ≤ n) : tail n d = G n d := by
  rw [tail,HallFixed.b_eq,Candidate.numerator,Cutoffs.tail_spec hd,Cutoffs.partialSum_spec]
  simp

structure Box where
  start : ℕ
  stop : ℕ
  low : ℕ
  high : ℕ
  unit : ℕ
  cap : ℕ

def test (b : Box) (d n : ℕ) : Bool :=
  decide (d+2 ≤ n ∧ b.start ≤ n ∧ n ≤ b.stop ∧
    b.low*n < 1000*d ∧ 1000*d < b.high*n ∧
    1000*2^d < b.unit * HallFixed.bin n (n-d) ∧
    b.cap * HallFixed.bin n (n-d) < 1000 * tail n d ∧
    tail (n-2) d < 2^d ∧ 2^d ≤ tail (n-1) d)

def Inside (b : Box) (n d : ℕ) : Prop :=
  b.start ≤ n ∧ n ≤ b.stop ∧ b.low*n < 1000*d ∧ 1000*d < b.high*n ∧
    1000*2^d < b.unit * n.choose d ∧ b.cap * n.choose d < 1000*G n d

variable {b : Box}

theorem verified (h : test b d n = true) : Inside b (threshold d+1) d := by
  obtain ⟨dn,hs,ht,hl,hu,hr,hk,lo,hi⟩ := of_decide_eq_true h
  rw [tail_eq (by omega)] at lo hi hk
  rw [HallFixed.bin_eq,Nat.choose_symm (by omega : d ≤ n)] at hr hk
  have eq : threshold d = n-1 := by
    apply Nat.le_antisymm
    · exact Nat.find_min' (show ∃ v, d ≤ v ∧ 2^d ≤ G v d from
        ⟨_,leaf_bound (embeds_double d)⟩) ⟨by omega,hi⟩
    · by_contra! h
      exact (not_le_of_gt lo) ((threshold_spec d).2.trans (Cutoffs.grows d (by omega)))
  rw [eq,Nat.sub_add_cancel (by omega)]
  exact ⟨hs,ht,hl,hu,hr,hk⟩

def block (b : Box) (i : ℕ) : List ℕ → Bool
  | [] => true
  | n :: ns => test b i n && block b (i+1) ns

theorem checked {l : List ℕ} {i : ℕ} (h : block b i l = true)
    (h1 : i ≤ d) (h2 : d < i+l.length) : Inside b (threshold d+1) d := by
  induction l generalizing i with
  | nil => simp at h2;omega
  | cons n ns ih =>
    rw [block,Bool.and_eq_true] at h
    rcases h1.eq_or_lt with rfl|lt
    · exact verified h.1
    · exact ih h.2 lt (by simp at h2;omega)
end TreeAudit.BlockBounds

import TreeAudit.Sweep

/-! Exact finite goal reduction. The mask is a packed list of those depths
which cannot be handled by the two-level extension and the proved base cases. -/
namespace TreeAudit.Window

def isolated (d : ℕ) := d ∈ ([51,52,54,55,57,58,61,62,64,67,77] : List ℕ)

def mark (d m n : ℕ) : Bool :=
  decide (50 ≤ d ∧ d < 12700 ∧ d ∉ ([51,52,54,55,57,58,61,62,64,67,77] : List ℕ) ∧ n < m+3)

def needed (d : ℕ) : Bool := mark d (Sweep.scan (d-2)).dim (Sweep.scan d).dim

theorem needed_iff (d : ℕ) : needed d = true ↔ pending d := by
  simp only [needed,mark,Sweep.dim,decide_eq_true_eq,pending]

def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n + if f n then 2^n else 0

theorem pack_lt (f : ℕ → Bool) (n : ℕ) : pack f n < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ i ih =>
    rw [pack,pow_succ]
    split <;> omega

theorem pack_bit (f : ℕ → Bool) {i n : ℕ} (hi : i<n) : (pack f n).testBit i=f i := by
  induction n with
  | zero => omega
  | succ j ih =>
    rw [pack]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
    · subst j
      have hr := pack_lt f i
      cases e : f i
      · simp [Nat.testBit_lt_two_pow hr]
      · rw [if_pos rfl,Nat.add_comm,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hr]
        rfl
    · split
      · rw [Nat.add_comm,Nat.testBit_two_pow_add_gt lt,ih lt]
      · simpa using ih lt

theorem pack_off (f : ℕ → Bool) {i n : ℕ} (hi : n ≤ i) :
    (pack f n).testBit i=false :=
  Nat.testBit_lt_two_pow ((pack_lt f n).trans_le (Nat.pow_le_pow_right (by decide) hi))

def count (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => count f k + (f k).toNat

theorem count_exact (f : ℕ → Bool) (n : ℕ) :
    ((Finset.range n).filter fun i => f i = true).card=count f n := by
  induction n with
  | zero => simp [count]
  | succ i ih =>
    rw [count,Finset.range_add_one,Finset.filter_insert]
    split
    · next h => simp [h,ih]
    · next h => simp [Bool.eq_false_iff.mpr h,ih]

end TreeAudit.Window

namespace TreeAudit.Window
theorem reduce_bool (h : ∀ d, d < 12700 → needed d = true → dimension d ≤ threshold d + 1) :
    OneExtra :=
  suffice (fun d hd => h d hd.2.1 ((needed_iff d).mpr hd))

/-- This code is an exact selector. Only its set bits need individual proofs. -/
def selector := pack needed 12700

theorem selected (d : ℕ) : selector.testBit d = true ↔ pending d := by
  by_cases h : d < 12700
  · rw [selector,pack_bit needed h,needed_iff]
  · rw [selector,pack_off needed (le_of_not_gt h)]
    simp [pending,h]

theorem finite_size :
    ((Finset.range 12700).filter (fun i => needed i = true)).card = count needed 12700 :=
  count_exact needed _

/-- For using an external packed certificate, equality must first be
checked by the Lean kernel. -/
theorem via_selector {k : ℕ} (hk : selector = k)
    (h : ∀ i, i < 12700 → k.testBit i = true → dimension i ≤ threshold i + 1) :
    OneExtra :=
  suffice fun d hd => h d hd.2.1 (hk ▸ (selected d).mpr hd)

end TreeAudit.Window

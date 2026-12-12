import TreeAudit.Tree

/-! Kernel-only evaluation of the counting thresholds in the thirteen exceptional cases.
This gives lower bounds and the target dimensions, not the upper certificates. -/
namespace TreeAudit.Cutoffs
open Finset
def partialSum (n : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => partialSum n k + n.descFactorial k / k.factorial

theorem partialSum_spec (n k : ℕ) :
    partialSum n k = ∑ i ∈ range k, n.choose i := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih => rw [partialSum,ih,sum_range_succ,← Nat.choose_eq_descFactorial_div_factorial]

theorem tail_spec {n d : ℕ} (hd : d ≤ n) : G n d = partialSum n (n-d+1) := by
  rw [partialSum_spec]
  refine sum_bij' (fun a _ => n-a) (fun a _ => n-a) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [mem_Icc] at ha; rw [mem_range]; dsimp; omega
  · intro a ha; simp only [mem_range] at ha; rw [mem_Icc]; dsimp; omega
  · intro a ha; simp only [mem_Icc] at ha; dsimp; omega
  · intro a ha; simp only [mem_range] at ha; dsimp; omega
  · intro a ha; exact (Nat.choose_symm (mem_Icc.mp ha).2).symm

theorem grows {m n : ℕ} (d : ℕ) (h : m ≤ n) : G m d ≤ G n d := by
  unfold G
  apply le_trans (sum_le_sum (s:=Icc d m) (fun k _ => Nat.choose_le_choose k h))
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (by intros; omega)

theorem test (d n : ℕ) (hd : d ≤ n-1)
    (lo : partialSum (n-1) (n-1-d+1) < 2^d)
    (hi : 2^d ≤ partialSum n (n-d+1)) : threshold d = n := by
  rw [← tail_spec hd] at lo
  have dn : d ≤ n := by omega
  rw [← tail_spec dn] at hi
  apply Nat.le_antisymm
  · exact Nat.find_min' (show ∃ v, d ≤ v ∧ 2^d ≤ G v d from
      ⟨_,leaf_bound (embeds_double d)⟩) ⟨dn,hi⟩
  · by_contra! h
    exact (not_le_of_gt lo) ((threshold_spec d).2.trans (grows d (by omega)))

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
theorem depth70 : threshold 70 = 92 :=
  test 70 92 (by decide) (by decide +kernel) (by decide +kernel)
theorem depth73 : threshold 73 = 96 :=
  test 73 96 (by decide) (by decide +kernel) (by decide +kernel)
theorem depth76 : threshold 76 = 100 :=
  test 76 100 (by decide) (by decide +kernel) (by decide +kernel)
theorem depth79 : threshold 79 = 104 :=
  test 79 104 (by decide) (by decide +kernel) (by decide +kernel)
theorem depth80 : threshold 80 = 105 :=
  test 80 105 (by decide) (by decide +kernel) (by decide +kernel)
theorem depth83 : threshold 83 = 109 :=
  test 83 109 (by decide) (by decide +kernel) (by decide +kernel)
theorem depth86 : threshold 86 = 113 :=
  test 86 113 (by decide) (by decide +kernel) (by decide +kernel)
theorem depth87 : threshold 87 = 114 :=
  test 87 114 (by decide) (by decide +kernel) (by decide +kernel)
theorem depth90 : threshold 90 = 118 :=
  test 90 118 (by decide) (by decide +kernel) (by decide +kernel)
theorem depth93 : threshold 93 = 122 :=
  test 93 122 (by decide) (by decide +kernel) (by decide +kernel)
theorem depth97 : threshold 97 = 127 :=
  test 97 127 (by decide) (by decide +kernel) (by decide +kernel)
theorem depth100 : threshold 100 = 131 :=
  test 100 131 (by decide) (by decide +kernel) (by decide +kernel)
theorem depth107 : threshold 107 = 140 :=
  test 107 140 (by decide) (by decide +kernel) (by decide +kernel)
end TreeAudit.Cutoffs

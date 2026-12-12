import ListBridge

/-! The lower index n-d in the author's follow-up comment cannot replace
the lower index d in the edited question. A direct counterexample at d=3. -/
namespace MO168099
open Finset

def CommentEnough (d n : ℕ) := 2^d ≤ ∑ i ∈ Icc (n-d) n, n.choose i

theorem comment_allows_d (d : ℕ) : CommentEnough d d := by
  unfold CommentEnough
  rw [Nat.sub_self,show Icc 0 d = range (d+1) by ext i; simp [Nat.lt_succ_iff],
    Nat.sum_range_choose]

theorem no_four_bits_at_three : ¬ Conditions 3 4 := by
  intro h
  have bad := (TreeAudit.leaf_bound (to_package h)).2
  have val : TreeAudit.G 4 3 = 5 := by
    rw [TreeAudit.G,show Icc 3 4 = ({3,4} : Finset ℕ) by
      ext i
      simp only [mem_Icc,mem_insert,mem_singleton]
      omega]
    simp [Nat.choose]
  rw [val] at bad
  exact (by decide : ¬ 2^3 ≤ 5) bad

theorem comment_reading_false :
    ¬ (∀ d n : ℕ, 0 < d → d ≤ n → CommentEnough d n → Conditions d (n+1)) :=
  fun h => no_four_bits_at_three (h 3 3 (by decide) le_rfl (comment_allows_d 3))

theorem complementary_tail {d n : ℕ} (hd : d ≤ n) :
    TreeAudit.G n d = ∑ i ∈ Icc 0 (n-d), n.choose i := by
  refine sum_bij' (fun k _ => n-k) (fun k _ => n-k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_Icc] at hk ⊢
    dsimp only
    omega
  · intro k hk
    rw [mem_Icc] at hk ⊢
    dsimp only
    omega
  · intro k hk
    exact Nat.sub_sub_self (mem_Icc.mp hk).2
  · intro k hk
    exact Nat.sub_sub_self ((mem_Icc.mp hk).2.trans (Nat.sub_le _ _))
  · intro k hk
    exact (Nat.choose_symm (mem_Icc.mp hk).2).symm

#print axioms comment_reading_false
#print axioms complementary_tail
end MO168099

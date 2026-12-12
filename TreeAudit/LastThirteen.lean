import TreeAudit.Proved70
import TreeAudit.Proved73
import TreeAudit.Proved76
import TreeAudit.Proved80
import TreeAudit.Proved83
import TreeAudit.Proved87
import TreeAudit.Proved90
import TreeAudit.Proved93
import TreeAudit.Proved97
import TreeAudit.Proved100
import TreeAudit.Proved107
import TreeAudit.Depth97
import TreeAudit.Subtree

/-! The thirteen formerly outstanding depths of the monotone embedding
    bound. Eleven are certified by the scalar grid method. Restricting the
    proved 80 and 87 instances gives 79 and 86, respectively. -/
namespace TreeAudit.LastThirteen

def cases : List ℕ := [70,73,76,79,80,83,86,87,90,93,97,100,107]

theorem tree79 : Embeds 79 105 :=
  Subtree.prune (d:=79) (n:=105) Fixed80.tree80

theorem tree86 : Embeds 86 114 :=
  Subtree.prune (d:=86) (n:=114) Fixed87.tree87

theorem one79 : dimension 79 ≤ threshold 79 + 1 :=
  Subtree.transfer 79 (by
    change threshold 80 ≤ threshold 79 + 1
    rw [Cutoffs.depth80,Cutoffs.depth79]) Fixed80.one80

theorem one86 : dimension 86 ≤ threshold 86 + 1 :=
  Subtree.transfer 86 (by
    change threshold 87 ≤ threshold 86 + 1
    rw [Cutoffs.depth87,Cutoffs.depth86]) Fixed87.one87

theorem exact87 : dimension 87 = 115 :=
  Nat.le_antisymm (dimension_le Fixed87.tree87) RootBound.depth87_lower

theorem exact97 : dimension 97 = 128 :=
  Nat.le_antisymm (dimension_le Fixed97.tree97) Depth97.depth97_lower

theorem all (d : ℕ) (hd : d ∈ cases) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 := by
  refine ⟨lower_bound d, ?_⟩
  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst d; exact Fixed70.one70
  · subst d; exact Fixed73.one73
  · subst d; exact Fixed76.one76
  · subst d; exact one79
  · subst d; exact Fixed80.one80
  · subst d; exact Fixed83.one83
  · subst d; exact one86
  · subst d; exact Fixed87.one87
  · subst d; exact Fixed90.one90
  · subst d; exact Fixed93.one93
  · subst d; exact Fixed97.one97
  · subst d; exact Fixed100.one100
  · subst d; exact Fixed107.one107

end TreeAudit.LastThirteen

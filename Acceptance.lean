import TreeAudit.AllDepths
import TreeAudit.LastThirteen

/-! Type checks on the exact universal statement, the word formulation
and the sharpness witness, independent of the audit root. -/
open TreeAudit Finset

example : TreeAudit.OneExtra := TreeAudit.one_extra

example : ∀ d : ℕ, 0 < d → TreeAudit.dimension d ≤ TreeAudit.threshold d + 1 :=
  TreeAudit.one_extra

example (d : ℕ) : threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 :=
  all_depths d

example (d n : ℕ) (h : 2^d ≤ ∑ i ∈ Icc d n, Nat.choose n i) :
    ∃ f : Original.Vertex d → Word (n+1), Function.Injective f ∧
    ∀ (i : ℕ) (hi : i < d) (x : Word (i+1)),
      Original.Rises (f ⟨i,hi.le,parent x⟩) (f ⟨i+1,hi,x⟩) :=
  binary_form d n h

example : dimension 14 = threshold 14 + 1 := sharp_fourteen
example : dimension 87 = 115 := LastThirteen.exact87
example : dimension 97 = 128 := LastThirteen.exact97

#print TreeAudit.OneExtra
#print TreeAudit.one_extra
#check TreeAudit.all_depths
#check TreeAudit.binary_form
#check TreeAudit.optimal_slack
#print axioms TreeAudit.one_extra
#print axioms TreeAudit.all_depths
#print axioms TreeAudit.binary_form
#print axioms TreeAudit.optimal_slack
#print axioms TreeAudit.sharp_binary_form

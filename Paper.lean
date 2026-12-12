import TreeAudit.AllDepths
import TreeAudit.LastThirteen
import FinalComparison

/-!
# 完全二叉树单调嵌入布尔格的一维上界
## A sharp one-coordinate bound for complete binary trees
GPT、甄喜亮、胡涵 · 2026-12-13

GPT is the AI system credited for assistance with the mathematics,
formalization, writing and automated checks.

This file collects the conclusions of the paper in reading order.
The proofs in TreeAudit and the independent list and set formulations in
supplement are imported unchanged. See paper/Lean.md for the construction
and verification/README.md for a complete build.
-/

namespace Paper
open TreeAudit Real Filter Topology

/-! ## §1. The counting threshold and the minimum dimension

The root is the empty word. Distinct vertices, even on different levels,
must have distinct labels. An edge can add more than one coordinate.
-/

/-- Theorem 1. The result holds also for the one-vertex tree. -/
theorem dimension_bounds (d : ℕ) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 :=
  all_depths d

/-- The least possible uniform additive constant is one. -/
theorem optimal_constant :
    IsLeast {c : ℕ | ∀ d : ℕ, dimension d ≤ threshold d + c} 1 :=
  optimal_slack

/-! ## §§2–6. Finite certificates and the uniform construction

TreeAudit.one_extra in AllDepths.lean combines these parts.
The thirteen depths below are a separate check on the finite argument.
-/

/-- Eleven direct constructions, with two more obtained by restriction. -/
theorem thirteen (d : ℕ)
    (hd : d ∈ [70,73,76,79,80,83,86,87,90,93,97,100,107]) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 :=
  LastThirteen.all d hd

/-! ## §7. Equivalent statements and sharpness -/

/-- Independent formulation in terms of lists of bits and least dimensions. -/
theorem original_question : MO168099.Conjecture :=
  MO168099.list_form

/-- The same result for the set formulation. -/
theorem set_formulation : MO168099.RegistryGoal :=
  MO168099.set_form

/-- The counting bound misses by one at depth 14. -/
theorem sharp_example : threshold 14 = 19 ∧ dimension 14 = 20 :=
  ⟨RootBound.depth14_threshold, Small.exact14⟩

theorem further_examples : dimension 87 = 115 ∧ dimension 97 = 128 :=
  ⟨LastThirteen.exact87, LastThirteen.exact97⟩

/-! ## §7.1. The asymptotic constant and a quantitative error bound -/

/-- Theorem 2. The entropy equation has a unique root in (1,2). -/
theorem unique_root : ∃! a : ℝ, MO168099.Rate a := by
  obtain ⟨a, ha, _, _⟩ := MO168099.rate_exists
  exact ⟨a, ha, fun _ hb => MO168099.rate_unique one_extra hb ha⟩

/-- The rate, its rational enclosure and convergence of the dimension ratio. -/
theorem asymptotic_constant : ∃! a : ℝ,
    129381/100000 < a ∧ a < 129382/100000 ∧
    a * log a - (a-1) * log (a-1) = log 2 ∧
    Tendsto (fun d : ℕ => (dimension d : ℝ)/d) atTop (𝓝 a) :=
  MO168099.exact_rate

/-- Explicit form of the logarithmic remainder, valid for every positive depth. -/
theorem remainder {a : ℝ} (ha : MO168099.Rate a) {d : ℕ} (hd : 0 < d) :
    a ≤ (dimension d : ℝ)/d ∧
    (dimension d : ℝ)/d ≤ a + 3/(d : ℝ) + (log (d : ℝ)/d) / log 2 :=
  MO168099.error_bound one_extra ha hd

#print axioms dimension_bounds
#print axioms optimal_constant
#print axioms thirteen
#print axioms original_question
#print axioms set_formulation
#print axioms sharp_example
#print axioms further_examples
#print axioms unique_root
#print axioms asymptotic_constant
#print axioms remainder

end Paper

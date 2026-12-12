import Consequences
import TreeAudit.AllDepths

/-! Apply the freshly compiled proof at its exact type and verify both
independent reformulations of the MathOverflow question. -/
namespace MO168099
open TreeAudit Real Filter Topology

theorem list_form : Conjecture :=
  conjecture_equivalence.mpr TreeAudit.one_extra

theorem set_form : RegistryGoal :=
  registry_equivalence.mpr TreeAudit.one_extra

theorem exact_rate : ∃! a : ℝ, Predicted a :=
  sharp_asymptotic TreeAudit.one_extra

theorem list_rate (M : ℕ → ℕ) (minimal : ∀ d, Least (Conditions d) (M d)) :
    ∃ a : ℝ, Predicted a ∧ Tendsto (fun d : ℕ => (M d : ℝ)/d) atTop (𝓝 a) :=
  limit_for_list_minima TreeAudit.one_extra M minimal

theorem rounded :
    ¬ Tendsto (fun d : ℕ => (dimension d:ℝ)/d) atTop (𝓝 (129/100:ℝ)) :=
  not_exactly_129 TreeAudit.one_extra

theorem sharp_example :
    Least (Enough 14) 19 ∧ Least (Conditions 14) 20 := by
  constructor
  · exact RootBound.depth14_threshold ▸ count_min 14
  · exact Small.exact14 ▸ dim_min 14

#print Conditions
#print Enough
#print Conjecture
#print Predicted
#check list_form
#check set_form
#check exact_rate
#check list_rate
#check sharp_example
#print axioms list_form
#print axioms set_form
#print axioms exact_rate
#print axioms list_rate
#print axioms rounded
#print axioms sharp_example
#print axioms comment_reading_false
end MO168099

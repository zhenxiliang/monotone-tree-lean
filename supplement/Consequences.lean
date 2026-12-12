import CommentCheck
import RegistryCheck
import RateLimit

/-! These lemmas are proved from the specified proposition, without
using the package's proof. FinalComparison supplies that proof separately. -/
namespace MO168099
open TreeAudit Real Filter Topology

def Predicted (a : ℝ) : Prop :=
  129381/100000 < a ∧ a < 129382/100000 ∧
  a*log a - (a-1)*log (a-1) = log 2 ∧
  Tendsto (fun d : ℕ => (dimension d:ℝ)/d) atTop (𝓝 a)

theorem sharp_asymptotic (h : OneExtra) : ∃! a : ℝ, Predicted a := by
  obtain ⟨a,ha,l,u⟩ := rate_exists
  refine ⟨a,⟨l,u,ha.2.2,limit_of_rate h ha⟩,?_⟩
  intro b hb
  exact tendsto_nhds_unique hb.2.2.2 (limit_of_rate h ha)

theorem not_exactly_129 (h : OneExtra) :
    ¬ Tendsto (fun d : ℕ => (dimension d:ℝ)/d) atTop (𝓝 (129/100:ℝ)) := by
  intro lt
  obtain ⟨a,ha,lo,_⟩ := rate_exists
  have eq := tendsto_nhds_unique lt (limit_of_rate h ha)
  linarith only [eq,lo]

theorem limit_for_list_minima (h : OneExtra) (M : ℕ → ℕ)
    (minimal : ∀ d, Least (Conditions d) (M d)) :
    ∃ a : ℝ, Predicted a ∧ Tendsto (fun d : ℕ => (M d : ℝ)/d) atTop (𝓝 a) := by
  obtain ⟨a,ha,_⟩ := sharp_asymptotic h
  have same : M = dimension := funext fun d => unique (minimal d) (dim_min d)
  exact ⟨a,ha,by rw [same];exact ha.2.2.2⟩

#print axioms sharp_asymptotic
#print axioms limit_for_list_minima
end MO168099

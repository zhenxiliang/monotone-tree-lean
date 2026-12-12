import TreeAudit.LongSum
import TreeAudit.LongSuccess

/-! Full analytic range of the one-extra-coordinate theorem. -/
namespace TreeAudit

theorem large_embedding {d : ℕ} (hd : 12700 ≤ d) : Embeds d (threshold d + 1) := by
  obtain ⟨j,B,safe⟩ := Bands.exists_safe (Asymptotic.location hd).2.2
  let v := LongPlan.of_safe hd safe
  obtain ⟨_,_,_,data,success⟩ :=
    LongSuccess.success_actual hd safe (LongPlan.spec v)
  exact LongPlan.conclude v data success

theorem large_one_extra (d : ℕ) (hd : 12700 ≤ d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d+1 :=
  ⟨lower_bound d, dimension_le (large_embedding hd)⟩

end TreeAudit

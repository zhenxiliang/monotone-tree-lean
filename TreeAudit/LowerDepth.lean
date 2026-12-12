import TreeAudit.LowerLongSum
import TreeAudit.LowerLongSuccess
import TreeAudit.MiddleDepth

/-! The intermediate band is proved by one analytic argument with j=37,
B=32 and smoothing length floor(38n/1000). No depth-by-depth data is used. -/
namespace TreeAudit

theorem lower_band_embedding {d : ℕ} (hd : 1010 ≤ d) (hd' : d ≤ 1899) :
    Embeds d (threshold d + 1) := by
  obtain ⟨lo,hi⟩ := LowerAsymptotic.dimensions hd hd'
  have safe := LowerBands.choose_band lo hi
  let v := LowerLongPlan.of_safe hd safe
  obtain ⟨_,_,_,data,success⟩ :=
    LowerLongSuccess.success_actual hd safe (LowerLongPlan.spec v)
  exact LowerLongPlan.conclude v data success

theorem lower_embedding {d : ℕ} (hd : 1010 ≤ d) :
    Embeds d (threshold d + 1) := by
  rcases lt_or_ge d 1900 with h|h
  · exact lower_band_embedding hd (by omega)
  · exact middle_embedding h

theorem lower_one_extra (d : ℕ) (hd : 1010 ≤ d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d+1 :=
  ⟨lower_bound d, dimension_le (lower_embedding hd)⟩

end TreeAudit

import TreeAudit.MiddleLongSum
import TreeAudit.MiddleLongSuccess
import TreeAudit.LargeDepth

/-! The intermediate band is proved by one analytic argument with j=42,
B=64 and smoothing length floor(29n/1000). No depth-by-depth data is used. -/
namespace TreeAudit

theorem middle_band_embedding {d : ℕ} (hd : 1900 ≤ d) (hd' : d ≤ 12699) :
    Embeds d (threshold d + 1) := by
  obtain ⟨lo,hi⟩ := MiddleAsymptotic.dimensions hd hd'
  have safe := MiddleBands.choose_band lo hi
  let v := MiddleLongPlan.of_safe hd safe
  obtain ⟨_,_,_,data,success⟩ :=
    MiddleLongSuccess.success_actual hd safe (MiddleLongPlan.spec v)
  exact MiddleLongPlan.conclude v data success

theorem middle_embedding {d : ℕ} (hd : 1900 ≤ d) :
    Embeds d (threshold d + 1) := by
  rcases lt_or_ge d 12700 with h|h
  · exact middle_band_embedding hd (by omega)
  · exact large_embedding h

theorem middle_one_extra (d : ℕ) (hd : 1900 ≤ d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d+1 :=
  ⟨lower_bound d, dimension_le (middle_embedding hd)⟩

end TreeAudit

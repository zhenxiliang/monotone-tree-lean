import TreeAudit.CompactLongSum
import TreeAudit.CompactLongSuccess
import TreeAudit.LowerDepth

/-! The intermediate band is proved by one analytic argument with j=31,
B=32 and smoothing length floor(44n/1000). No depth-by-depth data is used. -/
namespace TreeAudit

theorem compact_band_embedding {d : ℕ} (hd : 700 ≤ d) (hd' : d ≤ 1009) :
    Embeds d (threshold d + 1) := by
  obtain ⟨lo,hi⟩ := CompactAsymptotic.dimensions hd hd'
  have safe := CompactBands.choose_band lo hi
  let v := CompactLongPlan.of_safe hd safe
  obtain ⟨_,_,_,data,success⟩ :=
    CompactLongSuccess.success_actual hd safe (CompactLongPlan.spec v)
  exact CompactLongPlan.conclude v data success

theorem compact_embedding {d : ℕ} (hd : 700 ≤ d) :
    Embeds d (threshold d + 1) := by
  rcases lt_or_ge d 1010 with h|h
  · exact compact_band_embedding hd (by omega)
  · exact lower_embedding h

theorem compact_one_extra (d : ℕ) (hd : 700 ≤ d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d+1 :=
  ⟨lower_bound d, dimension_le (compact_embedding hd)⟩

end TreeAudit

import TreeAudit.LineLongSum
import TreeAudit.LineLongSuccess
import TreeAudit.CompactDepth

/-! A common analytic prescription for 500–699. The chosen dimensions are
verified by integer arithmetic. The normalized moments are certified over
intervals, using 31 prefix levels and both 32-slot and 16-slot blocks. -/
namespace TreeAudit

theorem line_band_embedding {d : ℕ} (hd : 500 ≤ d) (hd' : d ≤ 699) :
    Embeds d (threshold d + 1) := by
  obtain ⟨lo,hi⟩ := LineAsymptotic.dimensions hd hd'
  have safe := LineBands.choose_band lo hi
  let v := LineLongPlan.of_safe hd hd' safe
  obtain ⟨_,_,_,data,success⟩ :=
    LineLongSuccess.success_actual hd hd' safe (LineLongPlan.spec v)
  exact LineLongPlan.conclude v data success

theorem line_embedding {d : ℕ} (hd : 500 ≤ d) :
    Embeds d (threshold d + 1) := by
  rcases lt_or_ge d 700 with h|h
  · exact line_band_embedding hd (by omega)
  · exact compact_embedding h

theorem line_one_extra (d : ℕ) (hd : 500 ≤ d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d+1 :=
  ⟨lower_bound d, dimension_le (line_embedding hd)⟩

end TreeAudit

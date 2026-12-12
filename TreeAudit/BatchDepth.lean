import TreeAudit.BatchSelection
import TreeAudit.BatchTransfer

namespace TreeAudit

theorem batch_embedding {d : ℕ} (h : d ∈ batchDepths) :
    Embeds d (threshold d+1) := by
  obtain ⟨r,ok⟩ := batch_ok h
  exact Batch.Recipe.certified ok

theorem batch_one_extra (d : ℕ) (h : d ∈ batchDepths) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d+1 :=
  ⟨lower_bound d,dimension_le (batch_embedding h)⟩

end TreeAudit

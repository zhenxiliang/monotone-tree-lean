import TreeAudit.Coverage
import TreeAudit.LineDepth
import TreeAudit.BatchSelection

namespace TreeAudit.Coverage
set_option maxHeartbeats 40000000
set_option maxRecDepth 18000

theorem checked_batch : sweep batchDepths 287 500 = true := by decide +kernel

theorem from_batch (cert : AllProved batchDepths) (d : ℕ) (hd : 287 ≤ d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 :=
  lower_cutoff (fun k h => (line_one_extra k h).2) cert checked_batch d hd

end TreeAudit.Coverage

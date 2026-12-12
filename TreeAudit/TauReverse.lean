import TreeAudit.TauVerify
import TreeAudit.ReverseRows

namespace TreeAudit.TauCalc
open PlanFixed

def reverseColumn (p : Program) (e : ExternalInit p)
    (c : ℕ → ℕ → Partition) (t l : ℕ) : Bool :=
  if p.marked t l then (c t l).accepts (Reverse.fast p e t l) p.ell (p.rate t l) else true

theorem from_reverse {p : Program} {e : ExternalInit p}
    {c : ℕ → ℕ → Partition} {t l : ℕ} (ht : t ≤ p.n)
    (ok : reverseColumn p e c t l = true) : column p e c t l = true := by
  rwa [reverseColumn,Reverse.fast_eq p e l ht] at ok

end TreeAudit.TauCalc

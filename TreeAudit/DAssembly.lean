import TreeAudit.DList
import TreeAudit.Pair7
import TreeAudit.Pair10
import TreeAudit.Pair13

/-! All 80 depths of D follow from five large inputs. The smaller paired
templates are kernel checked in the three independent Pair modules. -/
namespace TreeAudit.DList

open PairedPacked

theorem from_five (P : Inputs) {d : ℕ} (hd : Covered d) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 :=
  from_pairs P pair7 pair10 pair13 hd

end TreeAudit.DList

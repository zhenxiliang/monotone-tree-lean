import TreeAudit.LinkGrid60
import TreeAudit.Regular60

namespace TreeAudit.Fixed60
theorem tree60 : Embeds 60 80 := embed_if_regular regular_all
theorem one60 : dimension 60 ≤ threshold 60 + 1 := by
  rw [threshold60]
  exact dimension_le tree60
end TreeAudit.Fixed60

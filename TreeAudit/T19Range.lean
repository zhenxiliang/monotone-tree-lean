import TreeAudit.T19
import TreeAudit.T19Core

/-! Consequences of the two kernel-checked, two-to-one tables. -/
namespace TreeAudit.T19Range
open TreeAudit.T19

theorem shift {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (E : Embeds k m) :
    Embeds (k+18) (m+24) := T19Core.shift table cap hk hm E

theorem shift18 (d : ℕ) (hd : 1 ≤ d) :
    dimension (d+18) ≤ dimension d + 24 := T19Core.shift18 table cap d hd

theorem exact20 : dimension 20 = 27 := T19Core.exact20 table cap
theorem exact35 : dimension 35 = 47 := T19Core.exact35 table cap
theorem exact38 : dimension 38 = 51 := T19Core.exact38 table cap

theorem e20 : Embeds 20 27 := T19Core.e20 table cap
theorem e35 : Embeds 35 47 := T19Core.e35 table cap
theorem e38 : Embeds 38 51 := T19Core.e38 table cap
theorem e50 : Embeds 50 67 := T19Core.e50 table cap
theorem e53 : Embeds 53 71 := T19Core.e53 table cap
theorem e56 : Embeds 56 75 := T19Core.e56 table cap

theorem through58 (d : ℕ) (hd : 1 ≤ d) (hmax : d ≤ 58) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 :=
  T19Core.through58 table cap d hd hmax

theorem further (d : ℕ) (hd : d ∈ ([61,62,64,65,67,68,71,74,77] : List ℕ)) :
    threshold d ≤ dimension d ∧ dimension d ≤ threshold d + 1 :=
  T19Core.further table cap d hd

end TreeAudit.T19Range

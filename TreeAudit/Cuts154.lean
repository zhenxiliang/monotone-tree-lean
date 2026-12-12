import TreeAudit.GridVerify
import TreeAudit.Mass154

/-! Compact interval endpoints. Grid acceptance is a separate kernel check. -/
namespace TreeAudit.Fixed154
open TreeAudit.GridCalc

def cuts117_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts117_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts118_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts118_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts119_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts119_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts120_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts120_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts121_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts121_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts122_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts122_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts123_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts123_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts124_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts124_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts125_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts125_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts126_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts126_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts127_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts127_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts128_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts128_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts129_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts129_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts130_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts130_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts131_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts131_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts132_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts132_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts133_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts133_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts134_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts134_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts135_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts135_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts136_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts136_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts137_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts137_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts138_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts138_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts139_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts139_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts140_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts140_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts141_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts141_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts142_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts142_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts143_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts143_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts143_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts144_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts144_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts144_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts146_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts146_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts146_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts147_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts147_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts147_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts148_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts148_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts148_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts149_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts149_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts149_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts150_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts150_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts150_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts150_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts151_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts151_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts151_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts151_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts151_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts151_6 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_6 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_7 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_8 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_9 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_10 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_11 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_12 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_13 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_14 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts153_0 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def at117 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts117_1 else (square 1)) else (if l = 2 then cuts117_2 else (square 1)))
def at118 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts118_1 else (square 1)) else (if l = 2 then cuts118_2 else (square 1)))
def at119 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts119_1 else (square 1)) else (if l = 2 then cuts119_2 else (square 1)))
def at120 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts120_1 else (square 1)) else (if l = 2 then cuts120_2 else (square 1)))
def at121 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts121_1 else (square 1)) else (if l = 2 then cuts121_2 else (square 1)))
def at122 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts122_1 else (square 1)) else (if l = 2 then cuts122_2 else (square 1)))
def at123 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts123_1 else (square 1)) else (if l = 2 then cuts123_2 else (square 1)))
def at124 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts124_1 else (square 1)) else (if l = 2 then cuts124_2 else (square 1)))
def at125 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts125_1 else (square 1)) else (if l = 2 then cuts125_2 else (square 1)))
def at126 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts126_1 else (square 1)) else (if l = 2 then cuts126_2 else (square 1)))
def at127 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts127_1 else (square 1)) else (if l = 2 then cuts127_2 else (square 1)))
def at128 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts128_1 else (square 1)) else (if l = 2 then cuts128_2 else (square 1)))
def at129 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts129_1 else (square 1)) else (if l = 2 then cuts129_2 else (square 1)))
def at130 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts130_1 else (square 1)) else (if l = 2 then cuts130_2 else (square 1)))
def at131 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts131_1 else (square 1)) else (if l = 2 then cuts131_2 else (square 1)))
def at132 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts132_1 else (square 1)) else (if l = 2 then cuts132_2 else (square 1)))
def at133 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts133_1 else (square 1)) else (if l = 2 then cuts133_2 else (square 1)))
def at134 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts134_1 else (square 1)) else (if l = 2 then cuts134_2 else (square 1)))
def at135 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts135_1 else (square 1)) else (if l = 2 then cuts135_2 else (square 1)))
def at136 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts136_1 else (square 1)) else (if l = 2 then cuts136_2 else (square 1)))
def at137 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts137_1 else (square 1)) else (if l = 2 then cuts137_2 else (square 1)))
def at138 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts138_1 else (square 1)) else (if l = 2 then cuts138_2 else (square 1)))
def at139 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts139_1 else (square 1)) else (if l = 2 then cuts139_2 else (square 1)))
def at140 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts140_1 else (square 1)) else (if l = 2 then cuts140_2 else (square 1)))
def at141 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts141_1 else (square 1)) else (if l = 2 then cuts141_2 else (square 1)))
def at142 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts142_1 else (square 1)) else (if l = 2 then cuts142_2 else (square 1)))
def at143 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts143_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts143_2 else (square 1)) else (if l = 3 then cuts143_3 else (square 1))))
def at144 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts144_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts144_2 else (square 1)) else (if l = 3 then cuts144_3 else (square 1))))
def at145 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts145_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts145_2 else (square 1)) else (if l = 3 then cuts145_3 else (square 1))))
def at146 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts146_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts146_2 else (square 1)) else (if l = 3 then cuts146_3 else (square 1))))
def at147 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts147_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts147_2 else (square 1)) else (if l = 3 then cuts147_3 else (square 1))))
def at148 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts148_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts148_2 else (square 1)) else (if l = 3 then cuts148_3 else (square 1))))
def at149 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts149_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts149_2 else (square 1)) else (if l = 3 then cuts149_3 else (square 1))))
def at150 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts150_1 else (square 1)) else (if l = 2 then cuts150_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts150_3 else (square 1)) else (if l = 4 then cuts150_4 else (square 1))))
def at151 (l : ℕ) : Cuts := (if l < 4 then (if l < 2 then (if l = 1 then cuts151_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts151_2 else (square 1)) else (if l = 3 then cuts151_3 else (square 1)))) else (if l < 5 then (if l = 4 then cuts151_4 else (square 1)) else (if l < 6 then (if l = 5 then cuts151_5 else (square 1)) else (if l = 6 then cuts151_6 else (square 1)))))
def at152 (l : ℕ) : Cuts := (if l < 8 then (if l < 5 then (if l < 3 then (if l = 2 then cuts152_2 else (square 1)) else (if l < 4 then (if l = 3 then cuts152_3 else (square 1)) else (if l = 4 then cuts152_4 else (square 1)))) else (if l < 6 then (if l = 5 then cuts152_5 else (square 1)) else (if l < 7 then (if l = 6 then cuts152_6 else (square 1)) else (if l = 7 then cuts152_7 else (square 1))))) else (if l < 11 then (if l < 9 then (if l = 8 then cuts152_8 else (square 1)) else (if l < 10 then (if l = 9 then cuts152_9 else (square 1)) else (if l = 10 then cuts152_10 else (square 1)))) else (if l < 13 then (if l < 12 then (if l = 11 then cuts152_11 else (square 1)) else (if l = 12 then cuts152_12 else (square 1))) else (if l < 14 then (if l = 13 then cuts152_13 else (square 1)) else (if l = 14 then cuts152_14 else (square 1))))))
def at153 (l : ℕ) : Cuts := (if l = 0 then cuts153_0 else (square 1))
def cuts (t l : ℕ) : Cuts := (if t < 135 then (if t < 126 then (if t < 121 then (if t < 119 then (if t < 118 then (if t = 117 then at117 l else (square 1)) else (if t = 118 then at118 l else (square 1))) else (if t < 120 then (if t = 119 then at119 l else (square 1)) else (if t = 120 then at120 l else (square 1)))) else (if t < 123 then (if t < 122 then (if t = 121 then at121 l else (square 1)) else (if t = 122 then at122 l else (square 1))) else (if t < 124 then (if t = 123 then at123 l else (square 1)) else (if t < 125 then (if t = 124 then at124 l else (square 1)) else (if t = 125 then at125 l else (square 1)))))) else (if t < 130 then (if t < 128 then (if t < 127 then (if t = 126 then at126 l else (square 1)) else (if t = 127 then at127 l else (square 1))) else (if t < 129 then (if t = 128 then at128 l else (square 1)) else (if t = 129 then at129 l else (square 1)))) else (if t < 132 then (if t < 131 then (if t = 130 then at130 l else (square 1)) else (if t = 131 then at131 l else (square 1))) else (if t < 133 then (if t = 132 then at132 l else (square 1)) else (if t < 134 then (if t = 133 then at133 l else (square 1)) else (if t = 134 then at134 l else (square 1))))))) else (if t < 144 then (if t < 139 then (if t < 137 then (if t < 136 then (if t = 135 then at135 l else (square 1)) else (if t = 136 then at136 l else (square 1))) else (if t < 138 then (if t = 137 then at137 l else (square 1)) else (if t = 138 then at138 l else (square 1)))) else (if t < 141 then (if t < 140 then (if t = 139 then at139 l else (square 1)) else (if t = 140 then at140 l else (square 1))) else (if t < 142 then (if t = 141 then at141 l else (square 1)) else (if t < 143 then (if t = 142 then at142 l else (square 1)) else (if t = 143 then at143 l else (square 1)))))) else (if t < 149 then (if t < 146 then (if t < 145 then (if t = 144 then at144 l else (square 1)) else (if t = 145 then at145 l else (square 1))) else (if t < 147 then (if t = 146 then at146 l else (square 1)) else (if t < 148 then (if t = 147 then at147 l else (square 1)) else (if t = 148 then at148 l else (square 1))))) else (if t < 151 then (if t < 150 then (if t = 149 then at149 l else (square 1)) else (if t = 150 then at150 l else (square 1))) else (if t < 152 then (if t = 151 then at151 l else (square 1)) else (if t < 153 then (if t = 152 then at152 l else (square 1)) else (if t = 153 then at153 l else (square 1))))))))
end TreeAudit.Fixed154

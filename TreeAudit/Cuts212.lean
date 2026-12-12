import TreeAudit.GridVerify
import TreeAudit.Mass212

/-! Compact interval endpoints. Grid acceptance is a separate kernel check. -/
namespace TreeAudit.Fixed212
open TreeAudit.GridCalc

def cuts168_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts168_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts169_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts169_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts170_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts170_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts171_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts171_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts172_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts172_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts173_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts173_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts174_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts174_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts175_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts175_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts177_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts177_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts178_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts178_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts179_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts179_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts180_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts180_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts181_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts181_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts182_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts182_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts183_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts183_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts184_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts184_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts185_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts185_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts186_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts186_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts187_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts187_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts188_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts188_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts189_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts189_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts190_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts190_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts191_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts191_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts192_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts192_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts194_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts194_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts195_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts195_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts196_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts196_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts197_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts197_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts198_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts198_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts199_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts199_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts200_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts200_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts201_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts201_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts202_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts202_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts203_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts203_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts203_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts204_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts204_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts204_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts205_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts205_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts205_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts206_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts206_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts206_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts207_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts207_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts207_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts208_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts208_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts208_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts208_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts209_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts209_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts209_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts209_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts209_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_6 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_7 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_8 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_9 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_10 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_11 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_12 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts211_0 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def at168 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts168_1 else (square 1)) else (if l = 2 then cuts168_2 else (square 1)))
def at169 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts169_1 else (square 1)) else (if l = 2 then cuts169_2 else (square 1)))
def at170 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts170_1 else (square 1)) else (if l = 2 then cuts170_2 else (square 1)))
def at171 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts171_1 else (square 1)) else (if l = 2 then cuts171_2 else (square 1)))
def at172 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts172_1 else (square 1)) else (if l = 2 then cuts172_2 else (square 1)))
def at173 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts173_1 else (square 1)) else (if l = 2 then cuts173_2 else (square 1)))
def at174 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts174_1 else (square 1)) else (if l = 2 then cuts174_2 else (square 1)))
def at175 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts175_1 else (square 1)) else (if l = 2 then cuts175_2 else (square 1)))
def at176 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts176_1 else (square 1)) else (if l = 2 then cuts176_2 else (square 1)))
def at177 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts177_1 else (square 1)) else (if l = 2 then cuts177_2 else (square 1)))
def at178 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts178_1 else (square 1)) else (if l = 2 then cuts178_2 else (square 1)))
def at179 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts179_1 else (square 1)) else (if l = 2 then cuts179_2 else (square 1)))
def at180 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts180_1 else (square 1)) else (if l = 2 then cuts180_2 else (square 1)))
def at181 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts181_1 else (square 1)) else (if l = 2 then cuts181_2 else (square 1)))
def at182 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts182_1 else (square 1)) else (if l = 2 then cuts182_2 else (square 1)))
def at183 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts183_1 else (square 1)) else (if l = 2 then cuts183_2 else (square 1)))
def at184 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts184_1 else (square 1)) else (if l = 2 then cuts184_2 else (square 1)))
def at185 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts185_1 else (square 1)) else (if l = 2 then cuts185_2 else (square 1)))
def at186 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts186_1 else (square 1)) else (if l = 2 then cuts186_2 else (square 1)))
def at187 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts187_1 else (square 1)) else (if l = 2 then cuts187_2 else (square 1)))
def at188 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts188_1 else (square 1)) else (if l = 2 then cuts188_2 else (square 1)))
def at189 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts189_1 else (square 1)) else (if l = 2 then cuts189_2 else (square 1)))
def at190 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts190_1 else (square 1)) else (if l = 2 then cuts190_2 else (square 1)))
def at191 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts191_1 else (square 1)) else (if l = 2 then cuts191_2 else (square 1)))
def at192 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts192_1 else (square 1)) else (if l = 2 then cuts192_2 else (square 1)))
def at193 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts193_1 else (square 1)) else (if l = 2 then cuts193_2 else (square 1)))
def at194 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts194_1 else (square 1)) else (if l = 2 then cuts194_2 else (square 1)))
def at195 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts195_1 else (square 1)) else (if l = 2 then cuts195_2 else (square 1)))
def at196 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts196_1 else (square 1)) else (if l = 2 then cuts196_2 else (square 1)))
def at197 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts197_1 else (square 1)) else (if l = 2 then cuts197_2 else (square 1)))
def at198 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts198_1 else (square 1)) else (if l = 2 then cuts198_2 else (square 1)))
def at199 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts199_1 else (square 1)) else (if l = 2 then cuts199_2 else (square 1)))
def at200 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts200_1 else (square 1)) else (if l = 2 then cuts200_2 else (square 1)))
def at201 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts201_1 else (square 1)) else (if l = 2 then cuts201_2 else (square 1)))
def at202 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts202_1 else (square 1)) else (if l = 2 then cuts202_2 else (square 1)))
def at203 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts203_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts203_2 else (square 1)) else (if l = 3 then cuts203_3 else (square 1))))
def at204 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts204_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts204_2 else (square 1)) else (if l = 3 then cuts204_3 else (square 1))))
def at205 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts205_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts205_2 else (square 1)) else (if l = 3 then cuts205_3 else (square 1))))
def at206 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts206_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts206_2 else (square 1)) else (if l = 3 then cuts206_3 else (square 1))))
def at207 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts207_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts207_2 else (square 1)) else (if l = 3 then cuts207_3 else (square 1))))
def at208 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts208_1 else (square 1)) else (if l = 2 then cuts208_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts208_3 else (square 1)) else (if l = 4 then cuts208_4 else (square 1))))
def at209 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts209_1 else (square 1)) else (if l = 2 then cuts209_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts209_3 else (square 1)) else (if l < 5 then (if l = 4 then cuts209_4 else (square 1)) else (if l = 5 then cuts209_5 else (square 1)))))
def at210 (l : ℕ) : Cuts := (if l < 7 then (if l < 4 then (if l < 3 then (if l = 2 then cuts210_2 else (square 1)) else (if l = 3 then cuts210_3 else (square 1))) else (if l < 5 then (if l = 4 then cuts210_4 else (square 1)) else (if l < 6 then (if l = 5 then cuts210_5 else (square 1)) else (if l = 6 then cuts210_6 else (square 1))))) else (if l < 10 then (if l < 8 then (if l = 7 then cuts210_7 else (square 1)) else (if l < 9 then (if l = 8 then cuts210_8 else (square 1)) else (if l = 9 then cuts210_9 else (square 1)))) else (if l < 11 then (if l = 10 then cuts210_10 else (square 1)) else (if l < 12 then (if l = 11 then cuts210_11 else (square 1)) else (if l = 12 then cuts210_12 else (square 1))))))
def at211 (l : ℕ) : Cuts := (if l = 0 then cuts211_0 else (square 1))
def cuts (t l : ℕ) : Cuts := (if t < 190 then (if t < 179 then (if t < 173 then (if t < 170 then (if t < 169 then (if t = 168 then at168 l else (square 1)) else (if t = 169 then at169 l else (square 1))) else (if t < 171 then (if t = 170 then at170 l else (square 1)) else (if t < 172 then (if t = 171 then at171 l else (square 1)) else (if t = 172 then at172 l else (square 1))))) else (if t < 176 then (if t < 174 then (if t = 173 then at173 l else (square 1)) else (if t < 175 then (if t = 174 then at174 l else (square 1)) else (if t = 175 then at175 l else (square 1)))) else (if t < 177 then (if t = 176 then at176 l else (square 1)) else (if t < 178 then (if t = 177 then at177 l else (square 1)) else (if t = 178 then at178 l else (square 1)))))) else (if t < 184 then (if t < 181 then (if t < 180 then (if t = 179 then at179 l else (square 1)) else (if t = 180 then at180 l else (square 1))) else (if t < 182 then (if t = 181 then at181 l else (square 1)) else (if t < 183 then (if t = 182 then at182 l else (square 1)) else (if t = 183 then at183 l else (square 1))))) else (if t < 187 then (if t < 185 then (if t = 184 then at184 l else (square 1)) else (if t < 186 then (if t = 185 then at185 l else (square 1)) else (if t = 186 then at186 l else (square 1)))) else (if t < 188 then (if t = 187 then at187 l else (square 1)) else (if t < 189 then (if t = 188 then at188 l else (square 1)) else (if t = 189 then at189 l else (square 1))))))) else (if t < 201 then (if t < 195 then (if t < 192 then (if t < 191 then (if t = 190 then at190 l else (square 1)) else (if t = 191 then at191 l else (square 1))) else (if t < 193 then (if t = 192 then at192 l else (square 1)) else (if t < 194 then (if t = 193 then at193 l else (square 1)) else (if t = 194 then at194 l else (square 1))))) else (if t < 198 then (if t < 196 then (if t = 195 then at195 l else (square 1)) else (if t < 197 then (if t = 196 then at196 l else (square 1)) else (if t = 197 then at197 l else (square 1)))) else (if t < 199 then (if t = 198 then at198 l else (square 1)) else (if t < 200 then (if t = 199 then at199 l else (square 1)) else (if t = 200 then at200 l else (square 1)))))) else (if t < 206 then (if t < 203 then (if t < 202 then (if t = 201 then at201 l else (square 1)) else (if t = 202 then at202 l else (square 1))) else (if t < 204 then (if t = 203 then at203 l else (square 1)) else (if t < 205 then (if t = 204 then at204 l else (square 1)) else (if t = 205 then at205 l else (square 1))))) else (if t < 209 then (if t < 207 then (if t = 206 then at206 l else (square 1)) else (if t < 208 then (if t = 207 then at207 l else (square 1)) else (if t = 208 then at208 l else (square 1)))) else (if t < 210 then (if t = 209 then at209 l else (square 1)) else (if t < 211 then (if t = 210 then at210 l else (square 1)) else (if t = 211 then at211 l else (square 1))))))))
end TreeAudit.Fixed212

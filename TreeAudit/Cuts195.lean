import TreeAudit.GridVerify
import TreeAudit.Mass195

/-! Compact interval endpoints. Grid acceptance is a separate kernel check. -/
namespace TreeAudit.Fixed195
open TreeAudit.GridCalc

def cuts149_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts149_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts150_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts150_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts151_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts151_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts152_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts153_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts153_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts154_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts154_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts155_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts155_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts156_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts156_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts157_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts157_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts158_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts158_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts159_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts159_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts160_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts160_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts161_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts161_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts162_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts162_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts163_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts163_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts164_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts164_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts165_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts165_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts166_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts166_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts167_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts167_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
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
def cuts182_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts183_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts183_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts183_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts184_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts184_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts184_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts185_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts185_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts185_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts186_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts186_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts186_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts187_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts187_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts187_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts188_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts188_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts188_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts189_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts189_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts189_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts190_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts190_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts190_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts191_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts191_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts191_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts191_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts192_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts192_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts192_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts192_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts192_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts192_6 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_6 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_7 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_8 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_9 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_10 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_11 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_12 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts193_13 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts194_0 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def at149 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts149_1 else (square 1)) else (if l = 2 then cuts149_2 else (square 1)))
def at150 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts150_1 else (square 1)) else (if l = 2 then cuts150_2 else (square 1)))
def at151 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts151_1 else (square 1)) else (if l = 2 then cuts151_2 else (square 1)))
def at152 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts152_1 else (square 1)) else (if l = 2 then cuts152_2 else (square 1)))
def at153 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts153_1 else (square 1)) else (if l = 2 then cuts153_2 else (square 1)))
def at154 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts154_1 else (square 1)) else (if l = 2 then cuts154_2 else (square 1)))
def at155 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts155_1 else (square 1)) else (if l = 2 then cuts155_2 else (square 1)))
def at156 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts156_1 else (square 1)) else (if l = 2 then cuts156_2 else (square 1)))
def at157 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts157_1 else (square 1)) else (if l = 2 then cuts157_2 else (square 1)))
def at158 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts158_1 else (square 1)) else (if l = 2 then cuts158_2 else (square 1)))
def at159 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts159_1 else (square 1)) else (if l = 2 then cuts159_2 else (square 1)))
def at160 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts160_1 else (square 1)) else (if l = 2 then cuts160_2 else (square 1)))
def at161 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts161_1 else (square 1)) else (if l = 2 then cuts161_2 else (square 1)))
def at162 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts162_1 else (square 1)) else (if l = 2 then cuts162_2 else (square 1)))
def at163 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts163_1 else (square 1)) else (if l = 2 then cuts163_2 else (square 1)))
def at164 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts164_1 else (square 1)) else (if l = 2 then cuts164_2 else (square 1)))
def at165 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts165_1 else (square 1)) else (if l = 2 then cuts165_2 else (square 1)))
def at166 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts166_1 else (square 1)) else (if l = 2 then cuts166_2 else (square 1)))
def at167 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts167_1 else (square 1)) else (if l = 2 then cuts167_2 else (square 1)))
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
def at182 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts182_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts182_2 else (square 1)) else (if l = 3 then cuts182_3 else (square 1))))
def at183 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts183_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts183_2 else (square 1)) else (if l = 3 then cuts183_3 else (square 1))))
def at184 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts184_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts184_2 else (square 1)) else (if l = 3 then cuts184_3 else (square 1))))
def at185 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts185_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts185_2 else (square 1)) else (if l = 3 then cuts185_3 else (square 1))))
def at186 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts186_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts186_2 else (square 1)) else (if l = 3 then cuts186_3 else (square 1))))
def at187 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts187_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts187_2 else (square 1)) else (if l = 3 then cuts187_3 else (square 1))))
def at188 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts188_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts188_2 else (square 1)) else (if l = 3 then cuts188_3 else (square 1))))
def at189 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts189_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts189_2 else (square 1)) else (if l = 3 then cuts189_3 else (square 1))))
def at190 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts190_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts190_2 else (square 1)) else (if l = 3 then cuts190_3 else (square 1))))
def at191 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts191_1 else (square 1)) else (if l = 2 then cuts191_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts191_3 else (square 1)) else (if l = 4 then cuts191_4 else (square 1))))
def at192 (l : ℕ) : Cuts := (if l < 4 then (if l < 2 then (if l = 1 then cuts192_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts192_2 else (square 1)) else (if l = 3 then cuts192_3 else (square 1)))) else (if l < 5 then (if l = 4 then cuts192_4 else (square 1)) else (if l < 6 then (if l = 5 then cuts192_5 else (square 1)) else (if l = 6 then cuts192_6 else (square 1)))))
def at193 (l : ℕ) : Cuts := (if l < 8 then (if l < 5 then (if l < 3 then (if l = 2 then cuts193_2 else (square 1)) else (if l < 4 then (if l = 3 then cuts193_3 else (square 1)) else (if l = 4 then cuts193_4 else (square 1)))) else (if l < 6 then (if l = 5 then cuts193_5 else (square 1)) else (if l < 7 then (if l = 6 then cuts193_6 else (square 1)) else (if l = 7 then cuts193_7 else (square 1))))) else (if l < 11 then (if l < 9 then (if l = 8 then cuts193_8 else (square 1)) else (if l < 10 then (if l = 9 then cuts193_9 else (square 1)) else (if l = 10 then cuts193_10 else (square 1)))) else (if l < 12 then (if l = 11 then cuts193_11 else (square 1)) else (if l < 13 then (if l = 12 then cuts193_12 else (square 1)) else (if l = 13 then cuts193_13 else (square 1))))))
def at194 (l : ℕ) : Cuts := (if l = 0 then cuts194_0 else (square 1))
def cuts (t l : ℕ) : Cuts := (if t < 172 then (if t < 160 then (if t < 154 then (if t < 151 then (if t < 150 then (if t = 149 then at149 l else (square 1)) else (if t = 150 then at150 l else (square 1))) else (if t < 152 then (if t = 151 then at151 l else (square 1)) else (if t < 153 then (if t = 152 then at152 l else (square 1)) else (if t = 153 then at153 l else (square 1))))) else (if t < 157 then (if t < 155 then (if t = 154 then at154 l else (square 1)) else (if t < 156 then (if t = 155 then at155 l else (square 1)) else (if t = 156 then at156 l else (square 1)))) else (if t < 158 then (if t = 157 then at157 l else (square 1)) else (if t < 159 then (if t = 158 then at158 l else (square 1)) else (if t = 159 then at159 l else (square 1)))))) else (if t < 166 then (if t < 163 then (if t < 161 then (if t = 160 then at160 l else (square 1)) else (if t < 162 then (if t = 161 then at161 l else (square 1)) else (if t = 162 then at162 l else (square 1)))) else (if t < 164 then (if t = 163 then at163 l else (square 1)) else (if t < 165 then (if t = 164 then at164 l else (square 1)) else (if t = 165 then at165 l else (square 1))))) else (if t < 169 then (if t < 167 then (if t = 166 then at166 l else (square 1)) else (if t < 168 then (if t = 167 then at167 l else (square 1)) else (if t = 168 then at168 l else (square 1)))) else (if t < 170 then (if t = 169 then at169 l else (square 1)) else (if t < 171 then (if t = 170 then at170 l else (square 1)) else (if t = 171 then at171 l else (square 1))))))) else (if t < 183 then (if t < 177 then (if t < 174 then (if t < 173 then (if t = 172 then at172 l else (square 1)) else (if t = 173 then at173 l else (square 1))) else (if t < 175 then (if t = 174 then at174 l else (square 1)) else (if t < 176 then (if t = 175 then at175 l else (square 1)) else (if t = 176 then at176 l else (square 1))))) else (if t < 180 then (if t < 178 then (if t = 177 then at177 l else (square 1)) else (if t < 179 then (if t = 178 then at178 l else (square 1)) else (if t = 179 then at179 l else (square 1)))) else (if t < 181 then (if t = 180 then at180 l else (square 1)) else (if t < 182 then (if t = 181 then at181 l else (square 1)) else (if t = 182 then at182 l else (square 1)))))) else (if t < 189 then (if t < 186 then (if t < 184 then (if t = 183 then at183 l else (square 1)) else (if t < 185 then (if t = 184 then at184 l else (square 1)) else (if t = 185 then at185 l else (square 1)))) else (if t < 187 then (if t = 186 then at186 l else (square 1)) else (if t < 188 then (if t = 187 then at187 l else (square 1)) else (if t = 188 then at188 l else (square 1))))) else (if t < 192 then (if t < 190 then (if t = 189 then at189 l else (square 1)) else (if t < 191 then (if t = 190 then at190 l else (square 1)) else (if t = 191 then at191 l else (square 1)))) else (if t < 193 then (if t = 192 then at192 l else (square 1)) else (if t < 194 then (if t = 193 then at193 l else (square 1)) else (if t = 194 then at194 l else (square 1))))))))
end TreeAudit.Fixed195

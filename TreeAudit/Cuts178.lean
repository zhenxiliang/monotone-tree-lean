import TreeAudit.GridVerify
import TreeAudit.Mass178

/-! Compact interval endpoints. Grid acceptance is a separate kernel check. -/
namespace TreeAudit.Fixed178
open TreeAudit.GridCalc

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
def cuts144_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts144_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts146_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts146_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts147_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts147_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts148_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts148_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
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
def cuts168_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts169_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts169_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts169_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts170_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts170_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts170_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts171_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts171_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts171_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts172_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts172_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts172_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts173_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts173_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts173_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts174_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts174_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts174_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts174_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts175_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts175_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts175_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts175_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts175_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_6 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_7 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_8 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_9 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_10 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_11 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_12 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts176_13 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts177_0 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def at138 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts138_1 else (square 1)) else (if l = 2 then cuts138_2 else (square 1)))
def at139 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts139_1 else (square 1)) else (if l = 2 then cuts139_2 else (square 1)))
def at140 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts140_1 else (square 1)) else (if l = 2 then cuts140_2 else (square 1)))
def at141 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts141_1 else (square 1)) else (if l = 2 then cuts141_2 else (square 1)))
def at142 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts142_1 else (square 1)) else (if l = 2 then cuts142_2 else (square 1)))
def at143 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts143_1 else (square 1)) else (if l = 2 then cuts143_2 else (square 1)))
def at144 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts144_1 else (square 1)) else (if l = 2 then cuts144_2 else (square 1)))
def at145 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts145_1 else (square 1)) else (if l = 2 then cuts145_2 else (square 1)))
def at146 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts146_1 else (square 1)) else (if l = 2 then cuts146_2 else (square 1)))
def at147 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts147_1 else (square 1)) else (if l = 2 then cuts147_2 else (square 1)))
def at148 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts148_1 else (square 1)) else (if l = 2 then cuts148_2 else (square 1)))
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
def at168 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts168_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts168_2 else (square 1)) else (if l = 3 then cuts168_3 else (square 1))))
def at169 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts169_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts169_2 else (square 1)) else (if l = 3 then cuts169_3 else (square 1))))
def at170 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts170_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts170_2 else (square 1)) else (if l = 3 then cuts170_3 else (square 1))))
def at171 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts171_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts171_2 else (square 1)) else (if l = 3 then cuts171_3 else (square 1))))
def at172 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts172_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts172_2 else (square 1)) else (if l = 3 then cuts172_3 else (square 1))))
def at173 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts173_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts173_2 else (square 1)) else (if l = 3 then cuts173_3 else (square 1))))
def at174 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts174_1 else (square 1)) else (if l = 2 then cuts174_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts174_3 else (square 1)) else (if l = 4 then cuts174_4 else (square 1))))
def at175 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts175_1 else (square 1)) else (if l = 2 then cuts175_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts175_3 else (square 1)) else (if l < 5 then (if l = 4 then cuts175_4 else (square 1)) else (if l = 5 then cuts175_5 else (square 1)))))
def at176 (l : ℕ) : Cuts := (if l < 8 then (if l < 5 then (if l < 3 then (if l = 2 then cuts176_2 else (square 1)) else (if l < 4 then (if l = 3 then cuts176_3 else (square 1)) else (if l = 4 then cuts176_4 else (square 1)))) else (if l < 6 then (if l = 5 then cuts176_5 else (square 1)) else (if l < 7 then (if l = 6 then cuts176_6 else (square 1)) else (if l = 7 then cuts176_7 else (square 1))))) else (if l < 11 then (if l < 9 then (if l = 8 then cuts176_8 else (square 1)) else (if l < 10 then (if l = 9 then cuts176_9 else (square 1)) else (if l = 10 then cuts176_10 else (square 1)))) else (if l < 12 then (if l = 11 then cuts176_11 else (square 1)) else (if l < 13 then (if l = 12 then cuts176_12 else (square 1)) else (if l = 13 then cuts176_13 else (square 1))))))
def at177 (l : ℕ) : Cuts := (if l = 0 then cuts177_0 else (square 1))
def cuts (t l : ℕ) : Cuts := (if t < 158 then (if t < 148 then (if t < 143 then (if t < 140 then (if t < 139 then (if t = 138 then at138 l else (square 1)) else (if t = 139 then at139 l else (square 1))) else (if t < 141 then (if t = 140 then at140 l else (square 1)) else (if t < 142 then (if t = 141 then at141 l else (square 1)) else (if t = 142 then at142 l else (square 1))))) else (if t < 145 then (if t < 144 then (if t = 143 then at143 l else (square 1)) else (if t = 144 then at144 l else (square 1))) else (if t < 146 then (if t = 145 then at145 l else (square 1)) else (if t < 147 then (if t = 146 then at146 l else (square 1)) else (if t = 147 then at147 l else (square 1)))))) else (if t < 153 then (if t < 150 then (if t < 149 then (if t = 148 then at148 l else (square 1)) else (if t = 149 then at149 l else (square 1))) else (if t < 151 then (if t = 150 then at150 l else (square 1)) else (if t < 152 then (if t = 151 then at151 l else (square 1)) else (if t = 152 then at152 l else (square 1))))) else (if t < 155 then (if t < 154 then (if t = 153 then at153 l else (square 1)) else (if t = 154 then at154 l else (square 1))) else (if t < 156 then (if t = 155 then at155 l else (square 1)) else (if t < 157 then (if t = 156 then at156 l else (square 1)) else (if t = 157 then at157 l else (square 1))))))) else (if t < 168 then (if t < 163 then (if t < 160 then (if t < 159 then (if t = 158 then at158 l else (square 1)) else (if t = 159 then at159 l else (square 1))) else (if t < 161 then (if t = 160 then at160 l else (square 1)) else (if t < 162 then (if t = 161 then at161 l else (square 1)) else (if t = 162 then at162 l else (square 1))))) else (if t < 165 then (if t < 164 then (if t = 163 then at163 l else (square 1)) else (if t = 164 then at164 l else (square 1))) else (if t < 166 then (if t = 165 then at165 l else (square 1)) else (if t < 167 then (if t = 166 then at166 l else (square 1)) else (if t = 167 then at167 l else (square 1)))))) else (if t < 173 then (if t < 170 then (if t < 169 then (if t = 168 then at168 l else (square 1)) else (if t = 169 then at169 l else (square 1))) else (if t < 171 then (if t = 170 then at170 l else (square 1)) else (if t < 172 then (if t = 171 then at171 l else (square 1)) else (if t = 172 then at172 l else (square 1))))) else (if t < 175 then (if t < 174 then (if t = 173 then at173 l else (square 1)) else (if t = 174 then at174 l else (square 1))) else (if t < 176 then (if t = 175 then at175 l else (square 1)) else (if t < 177 then (if t = 176 then at176 l else (square 1)) else (if t = 177 then at177 l else (square 1))))))))
end TreeAudit.Fixed178

import TreeAudit.GridVerify
import TreeAudit.Mass286

/-! Compact interval endpoints. Grid acceptance is a separate kernel check. -/
namespace TreeAudit.Fixed286
open TreeAudit.GridCalc

def cuts251_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts251_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts252_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts252_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts253_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts253_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts254_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts254_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts255_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts255_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts256_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts256_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts257_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts257_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts258_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts258_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts259_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts259_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts260_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts260_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts261_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts261_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts262_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts262_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts263_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts263_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts264_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts264_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts265_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts265_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts266_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts266_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts267_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts267_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts268_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts268_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts269_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts269_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts270_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts270_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts271_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts271_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts272_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts272_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts273_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts273_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts274_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts274_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts275_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts275_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts276_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts276_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts277_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts277_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts278_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts278_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts279_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts279_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts280_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts280_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts281_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts281_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts282_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts282_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts282_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts283_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts283_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts283_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts284_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts284_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts284_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts284_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts284_6 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts284_7 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts285_0 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def at251 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts251_1 else (square 1)) else (if l = 2 then cuts251_2 else (square 1)))
def at252 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts252_1 else (square 1)) else (if l = 2 then cuts252_2 else (square 1)))
def at253 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts253_1 else (square 1)) else (if l = 2 then cuts253_2 else (square 1)))
def at254 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts254_1 else (square 1)) else (if l = 2 then cuts254_2 else (square 1)))
def at255 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts255_1 else (square 1)) else (if l = 2 then cuts255_2 else (square 1)))
def at256 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts256_1 else (square 1)) else (if l = 2 then cuts256_2 else (square 1)))
def at257 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts257_1 else (square 1)) else (if l = 2 then cuts257_2 else (square 1)))
def at258 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts258_1 else (square 1)) else (if l = 2 then cuts258_2 else (square 1)))
def at259 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts259_1 else (square 1)) else (if l = 2 then cuts259_2 else (square 1)))
def at260 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts260_1 else (square 1)) else (if l = 2 then cuts260_2 else (square 1)))
def at261 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts261_1 else (square 1)) else (if l = 2 then cuts261_2 else (square 1)))
def at262 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts262_1 else (square 1)) else (if l = 2 then cuts262_2 else (square 1)))
def at263 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts263_1 else (square 1)) else (if l = 2 then cuts263_2 else (square 1)))
def at264 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts264_1 else (square 1)) else (if l = 2 then cuts264_2 else (square 1)))
def at265 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts265_1 else (square 1)) else (if l = 2 then cuts265_2 else (square 1)))
def at266 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts266_1 else (square 1)) else (if l = 2 then cuts266_2 else (square 1)))
def at267 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts267_1 else (square 1)) else (if l = 2 then cuts267_2 else (square 1)))
def at268 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts268_1 else (square 1)) else (if l = 2 then cuts268_2 else (square 1)))
def at269 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts269_1 else (square 1)) else (if l = 2 then cuts269_2 else (square 1)))
def at270 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts270_1 else (square 1)) else (if l = 2 then cuts270_2 else (square 1)))
def at271 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts271_1 else (square 1)) else (if l = 2 then cuts271_2 else (square 1)))
def at272 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts272_1 else (square 1)) else (if l = 2 then cuts272_2 else (square 1)))
def at273 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts273_1 else (square 1)) else (if l = 2 then cuts273_2 else (square 1)))
def at274 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts274_1 else (square 1)) else (if l = 2 then cuts274_2 else (square 1)))
def at275 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts275_1 else (square 1)) else (if l = 2 then cuts275_2 else (square 1)))
def at276 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts276_1 else (square 1)) else (if l = 2 then cuts276_2 else (square 1)))
def at277 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts277_1 else (square 1)) else (if l = 2 then cuts277_2 else (square 1)))
def at278 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts278_1 else (square 1)) else (if l = 2 then cuts278_2 else (square 1)))
def at279 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts279_1 else (square 1)) else (if l = 2 then cuts279_2 else (square 1)))
def at280 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts280_1 else (square 1)) else (if l = 2 then cuts280_2 else (square 1)))
def at281 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts281_1 else (square 1)) else (if l = 2 then cuts281_2 else (square 1)))
def at282 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts282_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts282_2 else (square 1)) else (if l = 3 then cuts282_3 else (square 1))))
def at283 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts283_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts283_2 else (square 1)) else (if l = 3 then cuts283_3 else (square 1))))
def at284 (l : ℕ) : Cuts := (if l < 5 then (if l < 3 then (if l = 2 then cuts284_2 else (square 1)) else (if l < 4 then (if l = 3 then cuts284_3 else (square 1)) else (if l = 4 then cuts284_4 else (square 1)))) else (if l < 6 then (if l = 5 then cuts284_5 else (square 1)) else (if l < 7 then (if l = 6 then cuts284_6 else (square 1)) else (if l = 7 then cuts284_7 else (square 1)))))
def at285 (l : ℕ) : Cuts := (if l = 0 then cuts285_0 else (square 1))
def cuts (t l : ℕ) : Cuts := (if t < 268 then (if t < 259 then (if t < 255 then (if t < 253 then (if t < 252 then (if t = 251 then at251 l else (square 1)) else (if t = 252 then at252 l else (square 1))) else (if t < 254 then (if t = 253 then at253 l else (square 1)) else (if t = 254 then at254 l else (square 1)))) else (if t < 257 then (if t < 256 then (if t = 255 then at255 l else (square 1)) else (if t = 256 then at256 l else (square 1))) else (if t < 258 then (if t = 257 then at257 l else (square 1)) else (if t = 258 then at258 l else (square 1))))) else (if t < 263 then (if t < 261 then (if t < 260 then (if t = 259 then at259 l else (square 1)) else (if t = 260 then at260 l else (square 1))) else (if t < 262 then (if t = 261 then at261 l else (square 1)) else (if t = 262 then at262 l else (square 1)))) else (if t < 265 then (if t < 264 then (if t = 263 then at263 l else (square 1)) else (if t = 264 then at264 l else (square 1))) else (if t < 266 then (if t = 265 then at265 l else (square 1)) else (if t < 267 then (if t = 266 then at266 l else (square 1)) else (if t = 267 then at267 l else (square 1))))))) else (if t < 277 then (if t < 272 then (if t < 270 then (if t < 269 then (if t = 268 then at268 l else (square 1)) else (if t = 269 then at269 l else (square 1))) else (if t < 271 then (if t = 270 then at270 l else (square 1)) else (if t = 271 then at271 l else (square 1)))) else (if t < 274 then (if t < 273 then (if t = 272 then at272 l else (square 1)) else (if t = 273 then at273 l else (square 1))) else (if t < 275 then (if t = 274 then at274 l else (square 1)) else (if t < 276 then (if t = 275 then at275 l else (square 1)) else (if t = 276 then at276 l else (square 1)))))) else (if t < 281 then (if t < 279 then (if t < 278 then (if t = 277 then at277 l else (square 1)) else (if t = 278 then at278 l else (square 1))) else (if t < 280 then (if t = 279 then at279 l else (square 1)) else (if t = 280 then at280 l else (square 1)))) else (if t < 283 then (if t < 282 then (if t = 281 then at281 l else (square 1)) else (if t = 282 then at282 l else (square 1))) else (if t < 284 then (if t = 283 then at283 l else (square 1)) else (if t < 285 then (if t = 284 then at284 l else (square 1)) else (if t = 285 then at285 l else (square 1))))))))
end TreeAudit.Fixed286

import TreeAudit.GridVerify
import TreeAudit.Mass259

/-! Compact interval endpoints. Grid acceptance is a separate kernel check. -/
namespace TreeAudit.Fixed259
open TreeAudit.GridCalc

def cuts225_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts225_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts226_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts226_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts227_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts227_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts228_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts228_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts229_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts229_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts230_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts230_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts231_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts231_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts232_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts232_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts233_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts233_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts234_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts234_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts235_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts235_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts236_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts236_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts237_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts237_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts238_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts238_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts239_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts239_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts240_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts240_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts241_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts241_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts242_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts242_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts243_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts243_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts244_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts244_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts245_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts245_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts246_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts246_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts247_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts247_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts248_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts248_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts249_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts249_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts250_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts250_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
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
def cuts255_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts256_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts256_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts256_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts256_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts257_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts257_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts257_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts257_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts257_6 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts257_7 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts257_8 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts258_0 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def at225 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts225_1 else (square 1)) else (if l = 2 then cuts225_2 else (square 1)))
def at226 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts226_1 else (square 1)) else (if l = 2 then cuts226_2 else (square 1)))
def at227 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts227_1 else (square 1)) else (if l = 2 then cuts227_2 else (square 1)))
def at228 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts228_1 else (square 1)) else (if l = 2 then cuts228_2 else (square 1)))
def at229 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts229_1 else (square 1)) else (if l = 2 then cuts229_2 else (square 1)))
def at230 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts230_1 else (square 1)) else (if l = 2 then cuts230_2 else (square 1)))
def at231 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts231_1 else (square 1)) else (if l = 2 then cuts231_2 else (square 1)))
def at232 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts232_1 else (square 1)) else (if l = 2 then cuts232_2 else (square 1)))
def at233 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts233_1 else (square 1)) else (if l = 2 then cuts233_2 else (square 1)))
def at234 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts234_1 else (square 1)) else (if l = 2 then cuts234_2 else (square 1)))
def at235 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts235_1 else (square 1)) else (if l = 2 then cuts235_2 else (square 1)))
def at236 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts236_1 else (square 1)) else (if l = 2 then cuts236_2 else (square 1)))
def at237 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts237_1 else (square 1)) else (if l = 2 then cuts237_2 else (square 1)))
def at238 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts238_1 else (square 1)) else (if l = 2 then cuts238_2 else (square 1)))
def at239 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts239_1 else (square 1)) else (if l = 2 then cuts239_2 else (square 1)))
def at240 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts240_1 else (square 1)) else (if l = 2 then cuts240_2 else (square 1)))
def at241 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts241_1 else (square 1)) else (if l = 2 then cuts241_2 else (square 1)))
def at242 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts242_1 else (square 1)) else (if l = 2 then cuts242_2 else (square 1)))
def at243 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts243_1 else (square 1)) else (if l = 2 then cuts243_2 else (square 1)))
def at244 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts244_1 else (square 1)) else (if l = 2 then cuts244_2 else (square 1)))
def at245 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts245_1 else (square 1)) else (if l = 2 then cuts245_2 else (square 1)))
def at246 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts246_1 else (square 1)) else (if l = 2 then cuts246_2 else (square 1)))
def at247 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts247_1 else (square 1)) else (if l = 2 then cuts247_2 else (square 1)))
def at248 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts248_1 else (square 1)) else (if l = 2 then cuts248_2 else (square 1)))
def at249 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts249_1 else (square 1)) else (if l = 2 then cuts249_2 else (square 1)))
def at250 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts250_1 else (square 1)) else (if l = 2 then cuts250_2 else (square 1)))
def at251 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts251_1 else (square 1)) else (if l = 2 then cuts251_2 else (square 1)))
def at252 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts252_1 else (square 1)) else (if l = 2 then cuts252_2 else (square 1)))
def at253 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts253_1 else (square 1)) else (if l = 2 then cuts253_2 else (square 1)))
def at254 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts254_1 else (square 1)) else (if l = 2 then cuts254_2 else (square 1)))
def at255 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts255_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts255_2 else (square 1)) else (if l = 3 then cuts255_3 else (square 1))))
def at256 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts256_1 else (square 1)) else (if l = 2 then cuts256_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts256_3 else (square 1)) else (if l = 4 then cuts256_4 else (square 1))))
def at257 (l : ℕ) : Cuts := (if l < 5 then (if l < 3 then (if l = 2 then cuts257_2 else (square 1)) else (if l < 4 then (if l = 3 then cuts257_3 else (square 1)) else (if l = 4 then cuts257_4 else (square 1)))) else (if l < 7 then (if l < 6 then (if l = 5 then cuts257_5 else (square 1)) else (if l = 6 then cuts257_6 else (square 1))) else (if l < 8 then (if l = 7 then cuts257_7 else (square 1)) else (if l = 8 then cuts257_8 else (square 1)))))
def at258 (l : ℕ) : Cuts := (if l = 0 then cuts258_0 else (square 1))
def cuts (t l : ℕ) : Cuts := (if t < 242 then (if t < 233 then (if t < 229 then (if t < 227 then (if t < 226 then (if t = 225 then at225 l else (square 1)) else (if t = 226 then at226 l else (square 1))) else (if t < 228 then (if t = 227 then at227 l else (square 1)) else (if t = 228 then at228 l else (square 1)))) else (if t < 231 then (if t < 230 then (if t = 229 then at229 l else (square 1)) else (if t = 230 then at230 l else (square 1))) else (if t < 232 then (if t = 231 then at231 l else (square 1)) else (if t = 232 then at232 l else (square 1))))) else (if t < 237 then (if t < 235 then (if t < 234 then (if t = 233 then at233 l else (square 1)) else (if t = 234 then at234 l else (square 1))) else (if t < 236 then (if t = 235 then at235 l else (square 1)) else (if t = 236 then at236 l else (square 1)))) else (if t < 239 then (if t < 238 then (if t = 237 then at237 l else (square 1)) else (if t = 238 then at238 l else (square 1))) else (if t < 240 then (if t = 239 then at239 l else (square 1)) else (if t < 241 then (if t = 240 then at240 l else (square 1)) else (if t = 241 then at241 l else (square 1))))))) else (if t < 250 then (if t < 246 then (if t < 244 then (if t < 243 then (if t = 242 then at242 l else (square 1)) else (if t = 243 then at243 l else (square 1))) else (if t < 245 then (if t = 244 then at244 l else (square 1)) else (if t = 245 then at245 l else (square 1)))) else (if t < 248 then (if t < 247 then (if t = 246 then at246 l else (square 1)) else (if t = 247 then at247 l else (square 1))) else (if t < 249 then (if t = 248 then at248 l else (square 1)) else (if t = 249 then at249 l else (square 1))))) else (if t < 254 then (if t < 252 then (if t < 251 then (if t = 250 then at250 l else (square 1)) else (if t = 251 then at251 l else (square 1))) else (if t < 253 then (if t = 252 then at252 l else (square 1)) else (if t = 253 then at253 l else (square 1)))) else (if t < 256 then (if t < 255 then (if t = 254 then at254 l else (square 1)) else (if t = 255 then at255 l else (square 1))) else (if t < 257 then (if t = 256 then at256 l else (square 1)) else (if t < 258 then (if t = 257 then at257 l else (square 1)) else (if t = 258 then at258 l else (square 1))))))))
end TreeAudit.Fixed259

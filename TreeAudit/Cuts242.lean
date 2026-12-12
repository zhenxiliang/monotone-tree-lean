import TreeAudit.GridVerify
import TreeAudit.Mass242

/-! Compact interval endpoints. Grid acceptance is a separate kernel check. -/
namespace TreeAudit.Fixed242
open TreeAudit.GridCalc

def cuts208_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts208_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts209_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts209_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts210_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts211_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts211_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts212_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts212_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts213_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts213_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts214_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts214_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts215_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts215_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts216_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts216_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts217_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts217_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts218_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts218_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts219_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts219_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts220_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts220_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts221_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts221_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts222_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts222_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts223_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts223_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts224_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts224_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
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
def cuts238_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts239_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts239_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts239_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts239_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts240_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts240_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts240_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts240_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts240_6 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts240_7 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts240_8 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts241_0 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def at208 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts208_1 else (square 1)) else (if l = 2 then cuts208_2 else (square 1)))
def at209 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts209_1 else (square 1)) else (if l = 2 then cuts209_2 else (square 1)))
def at210 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts210_1 else (square 1)) else (if l = 2 then cuts210_2 else (square 1)))
def at211 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts211_1 else (square 1)) else (if l = 2 then cuts211_2 else (square 1)))
def at212 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts212_1 else (square 1)) else (if l = 2 then cuts212_2 else (square 1)))
def at213 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts213_1 else (square 1)) else (if l = 2 then cuts213_2 else (square 1)))
def at214 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts214_1 else (square 1)) else (if l = 2 then cuts214_2 else (square 1)))
def at215 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts215_1 else (square 1)) else (if l = 2 then cuts215_2 else (square 1)))
def at216 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts216_1 else (square 1)) else (if l = 2 then cuts216_2 else (square 1)))
def at217 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts217_1 else (square 1)) else (if l = 2 then cuts217_2 else (square 1)))
def at218 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts218_1 else (square 1)) else (if l = 2 then cuts218_2 else (square 1)))
def at219 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts219_1 else (square 1)) else (if l = 2 then cuts219_2 else (square 1)))
def at220 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts220_1 else (square 1)) else (if l = 2 then cuts220_2 else (square 1)))
def at221 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts221_1 else (square 1)) else (if l = 2 then cuts221_2 else (square 1)))
def at222 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts222_1 else (square 1)) else (if l = 2 then cuts222_2 else (square 1)))
def at223 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts223_1 else (square 1)) else (if l = 2 then cuts223_2 else (square 1)))
def at224 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts224_1 else (square 1)) else (if l = 2 then cuts224_2 else (square 1)))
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
def at238 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts238_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts238_2 else (square 1)) else (if l = 3 then cuts238_3 else (square 1))))
def at239 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts239_1 else (square 1)) else (if l = 2 then cuts239_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts239_3 else (square 1)) else (if l = 4 then cuts239_4 else (square 1))))
def at240 (l : ℕ) : Cuts := (if l < 5 then (if l < 3 then (if l = 2 then cuts240_2 else (square 1)) else (if l < 4 then (if l = 3 then cuts240_3 else (square 1)) else (if l = 4 then cuts240_4 else (square 1)))) else (if l < 7 then (if l < 6 then (if l = 5 then cuts240_5 else (square 1)) else (if l = 6 then cuts240_6 else (square 1))) else (if l < 8 then (if l = 7 then cuts240_7 else (square 1)) else (if l = 8 then cuts240_8 else (square 1)))))
def at241 (l : ℕ) : Cuts := (if l = 0 then cuts241_0 else (square 1))
def cuts (t l : ℕ) : Cuts := (if t < 225 then (if t < 216 then (if t < 212 then (if t < 210 then (if t < 209 then (if t = 208 then at208 l else (square 1)) else (if t = 209 then at209 l else (square 1))) else (if t < 211 then (if t = 210 then at210 l else (square 1)) else (if t = 211 then at211 l else (square 1)))) else (if t < 214 then (if t < 213 then (if t = 212 then at212 l else (square 1)) else (if t = 213 then at213 l else (square 1))) else (if t < 215 then (if t = 214 then at214 l else (square 1)) else (if t = 215 then at215 l else (square 1))))) else (if t < 220 then (if t < 218 then (if t < 217 then (if t = 216 then at216 l else (square 1)) else (if t = 217 then at217 l else (square 1))) else (if t < 219 then (if t = 218 then at218 l else (square 1)) else (if t = 219 then at219 l else (square 1)))) else (if t < 222 then (if t < 221 then (if t = 220 then at220 l else (square 1)) else (if t = 221 then at221 l else (square 1))) else (if t < 223 then (if t = 222 then at222 l else (square 1)) else (if t < 224 then (if t = 223 then at223 l else (square 1)) else (if t = 224 then at224 l else (square 1))))))) else (if t < 233 then (if t < 229 then (if t < 227 then (if t < 226 then (if t = 225 then at225 l else (square 1)) else (if t = 226 then at226 l else (square 1))) else (if t < 228 then (if t = 227 then at227 l else (square 1)) else (if t = 228 then at228 l else (square 1)))) else (if t < 231 then (if t < 230 then (if t = 229 then at229 l else (square 1)) else (if t = 230 then at230 l else (square 1))) else (if t < 232 then (if t = 231 then at231 l else (square 1)) else (if t = 232 then at232 l else (square 1))))) else (if t < 237 then (if t < 235 then (if t < 234 then (if t = 233 then at233 l else (square 1)) else (if t = 234 then at234 l else (square 1))) else (if t < 236 then (if t = 235 then at235 l else (square 1)) else (if t = 236 then at236 l else (square 1)))) else (if t < 239 then (if t < 238 then (if t = 237 then at237 l else (square 1)) else (if t = 238 then at238 l else (square 1))) else (if t < 240 then (if t = 239 then at239 l else (square 1)) else (if t < 241 then (if t = 240 then at240 l else (square 1)) else (if t = 241 then at241 l else (square 1))))))))
end TreeAudit.Fixed242

import TreeAudit.GridVerify
import TreeAudit.Mass73

/-! Compact interval endpoints. Grid acceptance is a separate kernel check. -/
namespace TreeAudit.Fixed73
open TreeAudit.GridCalc

def cuts30_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts31_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts32_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts33_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts34_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts35_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts36_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts37_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts38_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts39_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts40_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts41_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts42_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts43_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts44_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts45_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts46_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts47_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts48_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts49_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts50_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts51_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts52_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts53_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts54_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts55_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts56_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts57_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts58_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts59_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts59_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts60_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts60_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts61_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts61_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts62_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts62_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts63_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts63_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts64_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts64_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts65_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts65_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts66_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts66_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts67_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts67_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts67_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts68_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts68_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts68_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts69_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts69_2 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 31466870 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts69_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts69_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts70_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts70_2 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 41865237 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts70_3 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 21221123 else 0)) else (if i < 3 then (if i = 2 then 55719651 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts70_4 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 47486947 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts70_5 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 46515430 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts70_6 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 33897302 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts70_7 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 22002505 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts70_8 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 38346103 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts71_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts71_3 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 26886405 else 0)) else (if i < 3 then (if i = 2 then 64547781 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts71_4 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 21212695 else 0)) else (if i < 3 then (if i = 2 then 47130360 else 0) else (if i < 4 then (if i = 3 then 74714621 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts71_5 : Cuts := ⟨5,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 15059463 else 0) else (if i = 2 then 34115389 else 0))) else (if i < 4 then (if i = 3 then 56149479 else 0) else (if i < 5 then (if i = 4 then 79151122 else 0) else (if i = 5 then 100000000 else 0))))⟩
def cuts71_6 : Cuts := ⟨5,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 15344711 else 0) else (if i = 2 then 34280578 else 0))) else (if i < 4 then (if i = 3 then 56244238 else 0) else (if i < 5 then (if i = 4 then 79199569 else 0) else (if i = 5 then 100000000 else 0))))⟩
def cuts71_7 : Cuts := ⟨5,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 14435039 else 0) else (if i = 2 then 33653920 else 0))) else (if i < 4 then (if i = 3 then 55913056 else 0) else (if i < 5 then (if i = 4 then 79100182 else 0) else (if i = 5 then 100000000 else 0))))⟩
def cuts71_8 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 23482723 else 0)) else (if i < 3 then (if i = 2 then 50694467 else 0) else (if i < 4 then (if i = 3 then 77484402 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts71_9 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 23077143 else 0)) else (if i < 3 then (if i = 2 then 50498547 else 0) else (if i < 4 then (if i = 3 then 77436176 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts71_10 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 23997481 else 0)) else (if i < 3 then (if i = 2 then 50968678 else 0) else (if i < 4 then (if i = 3 then 77587453 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts71_11 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 23220423 else 0)) else (if i < 3 then (if i = 2 then 50580315 else 0) else (if i < 4 then (if i = 3 then 77475482 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts71_12 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 23128332 else 0)) else (if i < 3 then (if i = 2 then 50526232 else 0) else (if i < 4 then (if i = 3 then 77457216 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts71_13 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 22824687 else 0)) else (if i < 3 then (if i = 2 then 50389589 else 0) else (if i < 4 then (if i = 3 then 77428633 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts71_14 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 38601469 else 0)) else (if i < 3 then (if i = 2 then 74005006 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts71_15 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 38048268 else 0)) else (if i < 3 then (if i = 2 then 73850512 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts71_16 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 38803367 else 0)) else (if i < 3 then (if i = 2 then 74065460 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts71_0 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 63323841 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts72_0 : Cuts := ⟨6,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 9892250 else 0) else (if i = 2 then 22999698 else 0))) else (if i < 5 then (if i < 4 then (if i = 3 then 39611425 else 0) else (if i = 4 then 59242201 else 0)) else (if i < 6 then (if i = 5 then 80186356 else 0) else (if i = 6 then 100000000 else 0))))⟩
def at30 (l : ℕ) : Cuts := (if l = 1 then cuts30_1 else (square 1))
def at31 (l : ℕ) : Cuts := (if l = 1 then cuts31_1 else (square 1))
def at32 (l : ℕ) : Cuts := (if l = 1 then cuts32_1 else (square 1))
def at33 (l : ℕ) : Cuts := (if l = 1 then cuts33_1 else (square 1))
def at34 (l : ℕ) : Cuts := (if l = 1 then cuts34_1 else (square 1))
def at35 (l : ℕ) : Cuts := (if l = 1 then cuts35_1 else (square 1))
def at36 (l : ℕ) : Cuts := (if l = 1 then cuts36_1 else (square 1))
def at37 (l : ℕ) : Cuts := (if l = 1 then cuts37_1 else (square 1))
def at38 (l : ℕ) : Cuts := (if l = 1 then cuts38_1 else (square 1))
def at39 (l : ℕ) : Cuts := (if l = 1 then cuts39_1 else (square 1))
def at40 (l : ℕ) : Cuts := (if l = 1 then cuts40_1 else (square 1))
def at41 (l : ℕ) : Cuts := (if l = 1 then cuts41_1 else (square 1))
def at42 (l : ℕ) : Cuts := (if l = 1 then cuts42_1 else (square 1))
def at43 (l : ℕ) : Cuts := (if l = 1 then cuts43_1 else (square 1))
def at44 (l : ℕ) : Cuts := (if l = 1 then cuts44_1 else (square 1))
def at45 (l : ℕ) : Cuts := (if l = 1 then cuts45_1 else (square 1))
def at46 (l : ℕ) : Cuts := (if l = 1 then cuts46_1 else (square 1))
def at47 (l : ℕ) : Cuts := (if l = 1 then cuts47_1 else (square 1))
def at48 (l : ℕ) : Cuts := (if l = 1 then cuts48_1 else (square 1))
def at49 (l : ℕ) : Cuts := (if l = 1 then cuts49_1 else (square 1))
def at50 (l : ℕ) : Cuts := (if l = 1 then cuts50_1 else (square 1))
def at51 (l : ℕ) : Cuts := (if l = 1 then cuts51_1 else (square 1))
def at52 (l : ℕ) : Cuts := (if l = 1 then cuts52_1 else (square 1))
def at53 (l : ℕ) : Cuts := (if l = 1 then cuts53_1 else (square 1))
def at54 (l : ℕ) : Cuts := (if l = 1 then cuts54_1 else (square 1))
def at55 (l : ℕ) : Cuts := (if l = 1 then cuts55_1 else (square 1))
def at56 (l : ℕ) : Cuts := (if l = 1 then cuts56_1 else (square 1))
def at57 (l : ℕ) : Cuts := (if l = 1 then cuts57_1 else (square 1))
def at58 (l : ℕ) : Cuts := (if l = 1 then cuts58_1 else (square 1))
def at59 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts59_1 else (square 1)) else (if l = 2 then cuts59_2 else (square 1)))
def at60 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts60_1 else (square 1)) else (if l = 2 then cuts60_2 else (square 1)))
def at61 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts61_1 else (square 1)) else (if l = 2 then cuts61_2 else (square 1)))
def at62 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts62_1 else (square 1)) else (if l = 2 then cuts62_2 else (square 1)))
def at63 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts63_1 else (square 1)) else (if l = 2 then cuts63_2 else (square 1)))
def at64 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts64_1 else (square 1)) else (if l = 2 then cuts64_2 else (square 1)))
def at65 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts65_1 else (square 1)) else (if l = 2 then cuts65_2 else (square 1)))
def at66 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts66_1 else (square 1)) else (if l = 2 then cuts66_2 else (square 1)))
def at67 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts67_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts67_2 else (square 1)) else (if l = 3 then cuts67_3 else (square 1))))
def at68 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts68_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts68_2 else (square 1)) else (if l = 3 then cuts68_3 else (square 1))))
def at69 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts69_1 else (square 1)) else (if l = 2 then cuts69_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts69_3 else (square 1)) else (if l = 4 then cuts69_4 else (square 1))))
def at70 (l : ℕ) : Cuts := (if l < 5 then (if l < 3 then (if l < 2 then (if l = 1 then cuts70_1 else (square 1)) else (if l = 2 then cuts70_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts70_3 else (square 1)) else (if l = 4 then cuts70_4 else (square 1)))) else (if l < 7 then (if l < 6 then (if l = 5 then cuts70_5 else (square 1)) else (if l = 6 then cuts70_6 else (square 1))) else (if l < 8 then (if l = 7 then cuts70_7 else (square 1)) else (if l = 8 then cuts70_8 else (square 1)))))
def at71 (l : ℕ) : Cuts := (if l < 9 then (if l < 5 then (if l < 3 then (if l < 2 then (if l = 0 then cuts71_0 else (square 1)) else (if l = 2 then cuts71_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts71_3 else (square 1)) else (if l = 4 then cuts71_4 else (square 1)))) else (if l < 7 then (if l < 6 then (if l = 5 then cuts71_5 else (square 1)) else (if l = 6 then cuts71_6 else (square 1))) else (if l < 8 then (if l = 7 then cuts71_7 else (square 1)) else (if l = 8 then cuts71_8 else (square 1))))) else (if l < 13 then (if l < 11 then (if l < 10 then (if l = 9 then cuts71_9 else (square 1)) else (if l = 10 then cuts71_10 else (square 1))) else (if l < 12 then (if l = 11 then cuts71_11 else (square 1)) else (if l = 12 then cuts71_12 else (square 1)))) else (if l < 15 then (if l < 14 then (if l = 13 then cuts71_13 else (square 1)) else (if l = 14 then cuts71_14 else (square 1))) else (if l < 16 then (if l = 15 then cuts71_15 else (square 1)) else (if l = 16 then cuts71_16 else (square 1))))))
def at72 (l : ℕ) : Cuts := (if l = 0 then cuts72_0 else (square 1))
def cuts (t l : ℕ) : Cuts := (if t < 51 then (if t < 40 then (if t < 35 then (if t < 32 then (if t < 31 then (if t = 30 then at30 l else (square 1)) else (if t = 31 then at31 l else (square 1))) else (if t < 33 then (if t = 32 then at32 l else (square 1)) else (if t < 34 then (if t = 33 then at33 l else (square 1)) else (if t = 34 then at34 l else (square 1))))) else (if t < 37 then (if t < 36 then (if t = 35 then at35 l else (square 1)) else (if t = 36 then at36 l else (square 1))) else (if t < 38 then (if t = 37 then at37 l else (square 1)) else (if t < 39 then (if t = 38 then at38 l else (square 1)) else (if t = 39 then at39 l else (square 1)))))) else (if t < 45 then (if t < 42 then (if t < 41 then (if t = 40 then at40 l else (square 1)) else (if t = 41 then at41 l else (square 1))) else (if t < 43 then (if t = 42 then at42 l else (square 1)) else (if t < 44 then (if t = 43 then at43 l else (square 1)) else (if t = 44 then at44 l else (square 1))))) else (if t < 48 then (if t < 46 then (if t = 45 then at45 l else (square 1)) else (if t < 47 then (if t = 46 then at46 l else (square 1)) else (if t = 47 then at47 l else (square 1)))) else (if t < 49 then (if t = 48 then at48 l else (square 1)) else (if t < 50 then (if t = 49 then at49 l else (square 1)) else (if t = 50 then at50 l else (square 1))))))) else (if t < 62 then (if t < 56 then (if t < 53 then (if t < 52 then (if t = 51 then at51 l else (square 1)) else (if t = 52 then at52 l else (square 1))) else (if t < 54 then (if t = 53 then at53 l else (square 1)) else (if t < 55 then (if t = 54 then at54 l else (square 1)) else (if t = 55 then at55 l else (square 1))))) else (if t < 59 then (if t < 57 then (if t = 56 then at56 l else (square 1)) else (if t < 58 then (if t = 57 then at57 l else (square 1)) else (if t = 58 then at58 l else (square 1)))) else (if t < 60 then (if t = 59 then at59 l else (square 1)) else (if t < 61 then (if t = 60 then at60 l else (square 1)) else (if t = 61 then at61 l else (square 1)))))) else (if t < 67 then (if t < 64 then (if t < 63 then (if t = 62 then at62 l else (square 1)) else (if t = 63 then at63 l else (square 1))) else (if t < 65 then (if t = 64 then at64 l else (square 1)) else (if t < 66 then (if t = 65 then at65 l else (square 1)) else (if t = 66 then at66 l else (square 1))))) else (if t < 70 then (if t < 68 then (if t = 67 then at67 l else (square 1)) else (if t < 69 then (if t = 68 then at68 l else (square 1)) else (if t = 69 then at69 l else (square 1)))) else (if t < 71 then (if t = 70 then at70 l else (square 1)) else (if t < 72 then (if t = 71 then at71 l else (square 1)) else (if t = 72 then at72 l else (square 1))))))))
end TreeAudit.Fixed73

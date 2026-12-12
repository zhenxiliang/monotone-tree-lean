import TreeAudit.GridVerify
import TreeAudit.Mass93

/-! Compact interval endpoints. Grid acceptance is a separate kernel check. -/
namespace TreeAudit.Fixed93
open TreeAudit.GridCalc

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
def cuts60_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts61_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts62_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts63_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts64_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts65_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts66_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts67_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts68_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts69_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts70_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts71_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts72_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts73_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts74_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts75_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts76_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts77_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts78_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts79_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts79_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts80_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts80_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts81_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts81_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts82_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts82_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts83_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts83_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts84_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts84_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts85_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts85_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts86_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts86_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts87_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts87_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts87_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts88_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts88_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts88_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts89_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts89_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts89_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts89_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts90_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts90_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts90_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts90_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts90_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts91_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts91_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts91_4 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 25160000 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts91_5 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 9436574 else 0)) else (if i < 3 then (if i = 2 then 35190577 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts91_6 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 10240334 else 0)) else (if i < 3 then (if i = 2 then 36852039 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts91_7 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 10809950 else 0)) else (if i < 3 then (if i = 2 then 37970758 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts91_8 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 10691414 else 0)) else (if i < 3 then (if i = 2 then 38432467 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts91_9 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 11254562 else 0)) else (if i < 3 then (if i = 2 then 39078499 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts91_10 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 33269957 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts91_11 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 33349070 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts91_12 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 32800281 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts91_13 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 32195854 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts91_14 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 29921799 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts91_15 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 27659673 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts91_16 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 25374465 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts91_17 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 30172130 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts92_0 : Cuts := ⟨5,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 19668822 else 0) else (if i = 2 then 44248652 else 0))) else (if i < 4 then (if i = 3 then 67175918 else 0) else (if i < 5 then (if i = 4 then 85991717 else 0) else (if i = 5 then 100000000 else 0))))⟩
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
def at59 (l : ℕ) : Cuts := (if l = 1 then cuts59_1 else (square 1))
def at60 (l : ℕ) : Cuts := (if l = 1 then cuts60_1 else (square 1))
def at61 (l : ℕ) : Cuts := (if l = 1 then cuts61_1 else (square 1))
def at62 (l : ℕ) : Cuts := (if l = 1 then cuts62_1 else (square 1))
def at63 (l : ℕ) : Cuts := (if l = 1 then cuts63_1 else (square 1))
def at64 (l : ℕ) : Cuts := (if l = 1 then cuts64_1 else (square 1))
def at65 (l : ℕ) : Cuts := (if l = 1 then cuts65_1 else (square 1))
def at66 (l : ℕ) : Cuts := (if l = 1 then cuts66_1 else (square 1))
def at67 (l : ℕ) : Cuts := (if l = 1 then cuts67_1 else (square 1))
def at68 (l : ℕ) : Cuts := (if l = 1 then cuts68_1 else (square 1))
def at69 (l : ℕ) : Cuts := (if l = 1 then cuts69_1 else (square 1))
def at70 (l : ℕ) : Cuts := (if l = 1 then cuts70_1 else (square 1))
def at71 (l : ℕ) : Cuts := (if l = 1 then cuts71_1 else (square 1))
def at72 (l : ℕ) : Cuts := (if l = 1 then cuts72_1 else (square 1))
def at73 (l : ℕ) : Cuts := (if l = 1 then cuts73_1 else (square 1))
def at74 (l : ℕ) : Cuts := (if l = 1 then cuts74_1 else (square 1))
def at75 (l : ℕ) : Cuts := (if l = 1 then cuts75_1 else (square 1))
def at76 (l : ℕ) : Cuts := (if l = 1 then cuts76_1 else (square 1))
def at77 (l : ℕ) : Cuts := (if l = 1 then cuts77_1 else (square 1))
def at78 (l : ℕ) : Cuts := (if l = 1 then cuts78_1 else (square 1))
def at79 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts79_1 else (square 1)) else (if l = 2 then cuts79_2 else (square 1)))
def at80 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts80_1 else (square 1)) else (if l = 2 then cuts80_2 else (square 1)))
def at81 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts81_1 else (square 1)) else (if l = 2 then cuts81_2 else (square 1)))
def at82 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts82_1 else (square 1)) else (if l = 2 then cuts82_2 else (square 1)))
def at83 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts83_1 else (square 1)) else (if l = 2 then cuts83_2 else (square 1)))
def at84 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts84_1 else (square 1)) else (if l = 2 then cuts84_2 else (square 1)))
def at85 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts85_1 else (square 1)) else (if l = 2 then cuts85_2 else (square 1)))
def at86 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts86_1 else (square 1)) else (if l = 2 then cuts86_2 else (square 1)))
def at87 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts87_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts87_2 else (square 1)) else (if l = 3 then cuts87_3 else (square 1))))
def at88 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts88_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts88_2 else (square 1)) else (if l = 3 then cuts88_3 else (square 1))))
def at89 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts89_1 else (square 1)) else (if l = 2 then cuts89_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts89_3 else (square 1)) else (if l = 4 then cuts89_4 else (square 1))))
def at90 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts90_1 else (square 1)) else (if l = 2 then cuts90_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts90_3 else (square 1)) else (if l < 5 then (if l = 4 then cuts90_4 else (square 1)) else (if l = 5 then cuts90_5 else (square 1)))))
def at91 (l : ℕ) : Cuts := (if l < 10 then (if l < 6 then (if l < 4 then (if l < 3 then (if l = 2 then cuts91_2 else (square 1)) else (if l = 3 then cuts91_3 else (square 1))) else (if l < 5 then (if l = 4 then cuts91_4 else (square 1)) else (if l = 5 then cuts91_5 else (square 1)))) else (if l < 8 then (if l < 7 then (if l = 6 then cuts91_6 else (square 1)) else (if l = 7 then cuts91_7 else (square 1))) else (if l < 9 then (if l = 8 then cuts91_8 else (square 1)) else (if l = 9 then cuts91_9 else (square 1))))) else (if l < 14 then (if l < 12 then (if l < 11 then (if l = 10 then cuts91_10 else (square 1)) else (if l = 11 then cuts91_11 else (square 1))) else (if l < 13 then (if l = 12 then cuts91_12 else (square 1)) else (if l = 13 then cuts91_13 else (square 1)))) else (if l < 16 then (if l < 15 then (if l = 14 then cuts91_14 else (square 1)) else (if l = 15 then cuts91_15 else (square 1))) else (if l < 17 then (if l = 16 then cuts91_16 else (square 1)) else (if l = 17 then cuts91_17 else (square 1))))))
def at92 (l : ℕ) : Cuts := (if l = 0 then cuts92_0 else (square 1))
def cuts (t l : ℕ) : Cuts := (if t < 65 then (if t < 51 then (if t < 44 then (if t < 41 then (if t < 39 then (if t = 38 then at38 l else (square 1)) else (if t < 40 then (if t = 39 then at39 l else (square 1)) else (if t = 40 then at40 l else (square 1)))) else (if t < 42 then (if t = 41 then at41 l else (square 1)) else (if t < 43 then (if t = 42 then at42 l else (square 1)) else (if t = 43 then at43 l else (square 1))))) else (if t < 47 then (if t < 45 then (if t = 44 then at44 l else (square 1)) else (if t < 46 then (if t = 45 then at45 l else (square 1)) else (if t = 46 then at46 l else (square 1)))) else (if t < 49 then (if t < 48 then (if t = 47 then at47 l else (square 1)) else (if t = 48 then at48 l else (square 1))) else (if t < 50 then (if t = 49 then at49 l else (square 1)) else (if t = 50 then at50 l else (square 1)))))) else (if t < 58 then (if t < 54 then (if t < 52 then (if t = 51 then at51 l else (square 1)) else (if t < 53 then (if t = 52 then at52 l else (square 1)) else (if t = 53 then at53 l else (square 1)))) else (if t < 56 then (if t < 55 then (if t = 54 then at54 l else (square 1)) else (if t = 55 then at55 l else (square 1))) else (if t < 57 then (if t = 56 then at56 l else (square 1)) else (if t = 57 then at57 l else (square 1))))) else (if t < 61 then (if t < 59 then (if t = 58 then at58 l else (square 1)) else (if t < 60 then (if t = 59 then at59 l else (square 1)) else (if t = 60 then at60 l else (square 1)))) else (if t < 63 then (if t < 62 then (if t = 61 then at61 l else (square 1)) else (if t = 62 then at62 l else (square 1))) else (if t < 64 then (if t = 63 then at63 l else (square 1)) else (if t = 64 then at64 l else (square 1))))))) else (if t < 79 then (if t < 72 then (if t < 68 then (if t < 66 then (if t = 65 then at65 l else (square 1)) else (if t < 67 then (if t = 66 then at66 l else (square 1)) else (if t = 67 then at67 l else (square 1)))) else (if t < 70 then (if t < 69 then (if t = 68 then at68 l else (square 1)) else (if t = 69 then at69 l else (square 1))) else (if t < 71 then (if t = 70 then at70 l else (square 1)) else (if t = 71 then at71 l else (square 1))))) else (if t < 75 then (if t < 73 then (if t = 72 then at72 l else (square 1)) else (if t < 74 then (if t = 73 then at73 l else (square 1)) else (if t = 74 then at74 l else (square 1)))) else (if t < 77 then (if t < 76 then (if t = 75 then at75 l else (square 1)) else (if t = 76 then at76 l else (square 1))) else (if t < 78 then (if t = 77 then at77 l else (square 1)) else (if t = 78 then at78 l else (square 1)))))) else (if t < 86 then (if t < 82 then (if t < 80 then (if t = 79 then at79 l else (square 1)) else (if t < 81 then (if t = 80 then at80 l else (square 1)) else (if t = 81 then at81 l else (square 1)))) else (if t < 84 then (if t < 83 then (if t = 82 then at82 l else (square 1)) else (if t = 83 then at83 l else (square 1))) else (if t < 85 then (if t = 84 then at84 l else (square 1)) else (if t = 85 then at85 l else (square 1))))) else (if t < 89 then (if t < 87 then (if t = 86 then at86 l else (square 1)) else (if t < 88 then (if t = 87 then at87 l else (square 1)) else (if t = 88 then at88 l else (square 1)))) else (if t < 91 then (if t < 90 then (if t = 89 then at89 l else (square 1)) else (if t = 90 then at90 l else (square 1))) else (if t < 92 then (if t = 91 then at91 l else (square 1)) else (if t = 92 then at92 l else (square 1))))))))
end TreeAudit.Fixed93

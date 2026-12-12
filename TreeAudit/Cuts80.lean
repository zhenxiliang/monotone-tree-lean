import TreeAudit.GridVerify
import TreeAudit.Mass80

/-! Compact interval endpoints. Grid acceptance is a separate kernel check. -/
namespace TreeAudit.Fixed80
open TreeAudit.GridCalc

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
def cuts60_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts61_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts62_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts63_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts64_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts65_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts65_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts66_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts66_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts67_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts67_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts68_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts68_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts69_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts69_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts70_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts70_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts71_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts71_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts72_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts72_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts73_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts73_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts73_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts74_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts74_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts74_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts75_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts75_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts75_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts76_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts76_2 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 31303454 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts76_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts76_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts77_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts77_2 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 19748417 else 0)) else (if i < 3 then (if i = 2 then 52623223 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts77_3 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 23289563 else 0)) else (if i < 3 then (if i = 2 then 58419535 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts77_4 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 49290984 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts77_5 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 45156780 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts77_6 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 30515908 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts77_7 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 44598256 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts78_2 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 24516106 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts78_3 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 20985742 else 0)) else (if i < 3 then (if i = 2 then 46400436 else 0) else (if i < 4 then (if i = 3 then 74217209 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts78_4 : Cuts := ⟨6,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 12702868 else 0) else (if i = 2 then 28544519 else 0))) else (if i < 5 then (if i < 4 then (if i = 3 then 46960167 else 0) else (if i = 4 then 66579054 else 0)) else (if i < 6 then (if i = 5 then 84967768 else 0) else (if i = 6 then 100000000 else 0))))⟩
def cuts78_5 : Cuts := ⟨5,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 18719187 else 0) else (if i = 2 then 40793211 else 0))) else (if i < 4 then (if i = 3 then 63619265 else 0) else (if i < 5 then (if i = 4 then 84132733 else 0) else (if i = 5 then 100000000 else 0))))⟩
def cuts78_6 : Cuts := ⟨5,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 18262186 else 0) else (if i = 2 then 40487019 else 0))) else (if i < 4 then (if i = 3 then 63480688 else 0) else (if i < 5 then (if i = 4 then 84106313 else 0) else (if i = 5 then 100000000 else 0))))⟩
def cuts78_7 : Cuts := ⟨5,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 18716068 else 0) else (if i = 2 then 40773474 else 0))) else (if i < 4 then (if i = 3 then 63639537 else 0) else (if i < 5 then (if i = 4 then 84170301 else 0) else (if i = 5 then 100000000 else 0))))⟩
def cuts78_8 : Cuts := ⟨5,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 18505723 else 0) else (if i = 2 then 40631806 else 0))) else (if i < 4 then (if i = 3 then 63575837 else 0) else (if i < 5 then (if i = 4 then 84158776 else 0) else (if i = 5 then 100000000 else 0))))⟩
def cuts78_9 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 28171976 else 0)) else (if i < 3 then (if i = 2 then 57776459 else 0) else (if i < 4 then (if i = 3 then 82567432 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts78_10 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 28899508 else 0)) else (if i < 3 then (if i = 2 then 58097152 else 0) else (if i < 4 then (if i = 3 then 82650713 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts78_11 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 27987152 else 0)) else (if i < 3 then (if i = 2 then 57684431 else 0) else (if i < 4 then (if i = 3 then 82545123 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts78_12 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 29223433 else 0)) else (if i < 3 then (if i = 2 then 58274791 else 0) else (if i < 4 then (if i = 3 then 82719745 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts78_13 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 23879860 else 0)) else (if i < 3 then (if i = 2 then 55835978 else 0) else (if i < 4 then (if i = 3 then 82066605 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts78_14 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 28654117 else 0)) else (if i < 3 then (if i = 2 then 58015266 else 0) else (if i < 4 then (if i = 3 then 82654300 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts78_0 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 71074370 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts79_0 : Cuts := ⟨5,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 19384980 else 0) else (if i = 2 then 41616587 else 0))) else (if i < 4 then (if i = 3 then 64236992 else 0) else (if i < 5 then (if i = 4 then 84290381 else 0) else (if i = 5 then 100000000 else 0))))⟩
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
def at59 (l : ℕ) : Cuts := (if l = 1 then cuts59_1 else (square 1))
def at60 (l : ℕ) : Cuts := (if l = 1 then cuts60_1 else (square 1))
def at61 (l : ℕ) : Cuts := (if l = 1 then cuts61_1 else (square 1))
def at62 (l : ℕ) : Cuts := (if l = 1 then cuts62_1 else (square 1))
def at63 (l : ℕ) : Cuts := (if l = 1 then cuts63_1 else (square 1))
def at64 (l : ℕ) : Cuts := (if l = 1 then cuts64_1 else (square 1))
def at65 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts65_1 else (square 1)) else (if l = 2 then cuts65_2 else (square 1)))
def at66 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts66_1 else (square 1)) else (if l = 2 then cuts66_2 else (square 1)))
def at67 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts67_1 else (square 1)) else (if l = 2 then cuts67_2 else (square 1)))
def at68 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts68_1 else (square 1)) else (if l = 2 then cuts68_2 else (square 1)))
def at69 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts69_1 else (square 1)) else (if l = 2 then cuts69_2 else (square 1)))
def at70 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts70_1 else (square 1)) else (if l = 2 then cuts70_2 else (square 1)))
def at71 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts71_1 else (square 1)) else (if l = 2 then cuts71_2 else (square 1)))
def at72 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts72_1 else (square 1)) else (if l = 2 then cuts72_2 else (square 1)))
def at73 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts73_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts73_2 else (square 1)) else (if l = 3 then cuts73_3 else (square 1))))
def at74 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts74_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts74_2 else (square 1)) else (if l = 3 then cuts74_3 else (square 1))))
def at75 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts75_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts75_2 else (square 1)) else (if l = 3 then cuts75_3 else (square 1))))
def at76 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts76_1 else (square 1)) else (if l = 2 then cuts76_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts76_3 else (square 1)) else (if l = 4 then cuts76_4 else (square 1))))
def at77 (l : ℕ) : Cuts := (if l < 4 then (if l < 2 then (if l = 1 then cuts77_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts77_2 else (square 1)) else (if l = 3 then cuts77_3 else (square 1)))) else (if l < 6 then (if l < 5 then (if l = 4 then cuts77_4 else (square 1)) else (if l = 5 then cuts77_5 else (square 1))) else (if l < 7 then (if l = 6 then cuts77_6 else (square 1)) else (if l = 7 then cuts77_7 else (square 1)))))
def at78 (l : ℕ) : Cuts := (if l < 8 then (if l < 4 then (if l < 2 then (if l = 0 then cuts78_0 else (square 1)) else (if l < 3 then (if l = 2 then cuts78_2 else (square 1)) else (if l = 3 then cuts78_3 else (square 1)))) else (if l < 6 then (if l < 5 then (if l = 4 then cuts78_4 else (square 1)) else (if l = 5 then cuts78_5 else (square 1))) else (if l < 7 then (if l = 6 then cuts78_6 else (square 1)) else (if l = 7 then cuts78_7 else (square 1))))) else (if l < 11 then (if l < 9 then (if l = 8 then cuts78_8 else (square 1)) else (if l < 10 then (if l = 9 then cuts78_9 else (square 1)) else (if l = 10 then cuts78_10 else (square 1)))) else (if l < 13 then (if l < 12 then (if l = 11 then cuts78_11 else (square 1)) else (if l = 12 then cuts78_12 else (square 1))) else (if l < 14 then (if l = 13 then cuts78_13 else (square 1)) else (if l = 14 then cuts78_14 else (square 1))))))
def at79 (l : ℕ) : Cuts := (if l = 0 then cuts79_0 else (square 1))
def cuts (t l : ℕ) : Cuts := (if t < 56 then (if t < 44 then (if t < 38 then (if t < 35 then (if t < 34 then (if t = 33 then at33 l else (square 1)) else (if t = 34 then at34 l else (square 1))) else (if t < 36 then (if t = 35 then at35 l else (square 1)) else (if t < 37 then (if t = 36 then at36 l else (square 1)) else (if t = 37 then at37 l else (square 1))))) else (if t < 41 then (if t < 39 then (if t = 38 then at38 l else (square 1)) else (if t < 40 then (if t = 39 then at39 l else (square 1)) else (if t = 40 then at40 l else (square 1)))) else (if t < 42 then (if t = 41 then at41 l else (square 1)) else (if t < 43 then (if t = 42 then at42 l else (square 1)) else (if t = 43 then at43 l else (square 1)))))) else (if t < 50 then (if t < 47 then (if t < 45 then (if t = 44 then at44 l else (square 1)) else (if t < 46 then (if t = 45 then at45 l else (square 1)) else (if t = 46 then at46 l else (square 1)))) else (if t < 48 then (if t = 47 then at47 l else (square 1)) else (if t < 49 then (if t = 48 then at48 l else (square 1)) else (if t = 49 then at49 l else (square 1))))) else (if t < 53 then (if t < 51 then (if t = 50 then at50 l else (square 1)) else (if t < 52 then (if t = 51 then at51 l else (square 1)) else (if t = 52 then at52 l else (square 1)))) else (if t < 54 then (if t = 53 then at53 l else (square 1)) else (if t < 55 then (if t = 54 then at54 l else (square 1)) else (if t = 55 then at55 l else (square 1))))))) else (if t < 68 then (if t < 62 then (if t < 59 then (if t < 57 then (if t = 56 then at56 l else (square 1)) else (if t < 58 then (if t = 57 then at57 l else (square 1)) else (if t = 58 then at58 l else (square 1)))) else (if t < 60 then (if t = 59 then at59 l else (square 1)) else (if t < 61 then (if t = 60 then at60 l else (square 1)) else (if t = 61 then at61 l else (square 1))))) else (if t < 65 then (if t < 63 then (if t = 62 then at62 l else (square 1)) else (if t < 64 then (if t = 63 then at63 l else (square 1)) else (if t = 64 then at64 l else (square 1)))) else (if t < 66 then (if t = 65 then at65 l else (square 1)) else (if t < 67 then (if t = 66 then at66 l else (square 1)) else (if t = 67 then at67 l else (square 1)))))) else (if t < 74 then (if t < 71 then (if t < 69 then (if t = 68 then at68 l else (square 1)) else (if t < 70 then (if t = 69 then at69 l else (square 1)) else (if t = 70 then at70 l else (square 1)))) else (if t < 72 then (if t = 71 then at71 l else (square 1)) else (if t < 73 then (if t = 72 then at72 l else (square 1)) else (if t = 73 then at73 l else (square 1))))) else (if t < 77 then (if t < 75 then (if t = 74 then at74 l else (square 1)) else (if t < 76 then (if t = 75 then at75 l else (square 1)) else (if t = 76 then at76 l else (square 1)))) else (if t < 78 then (if t = 77 then at77 l else (square 1)) else (if t < 79 then (if t = 78 then at78 l else (square 1)) else (if t = 79 then at79 l else (square 1))))))))
end TreeAudit.Fixed80

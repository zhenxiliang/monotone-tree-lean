import TreeAudit.GridVerify
import TreeAudit.Mass66

/-! Compact interval endpoints. Grid acceptance is a separate kernel check. -/
namespace TreeAudit.Fixed66
open TreeAudit.GridCalc

def cuts27_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts28_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts29_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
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
def cuts52_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts53_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts53_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts54_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts54_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts55_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts55_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts56_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts56_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts57_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts57_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts58_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts58_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts59_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts59_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts59_0 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts60_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts60_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts60_0 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts61_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts61_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts61_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts61_0 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts62_1 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 32599091 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts62_2 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 33030352 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts62_3 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 32355728 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts62_0 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts63_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts63_2 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 15472226 else 0)) else (if i < 3 then (if i = 2 then 37718475 else 0) else (if i < 4 then (if i = 3 then 66198400 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts63_3 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 31532545 else 0)) else (if i < 3 then (if i = 2 then 67837796 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts63_4 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 59100991 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts63_5 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 33545613 else 0)) else (if i < 3 then (if i = 2 then 68916892 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts63_0 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 8078656 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts64_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts64_3 : Cuts := ⟨2,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 70810414 else 0) else (if i = 2 then 100000000 else 0)))⟩
def cuts64_4 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 47859831 else 0)) else (if i < 3 then (if i = 2 then 81122768 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts64_5 : Cuts := ⟨4,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 33025418 else 0)) else (if i < 3 then (if i = 2 then 62160144 else 0) else (if i < 4 then (if i = 3 then 84619569 else 0) else (if i = 4 then 100000000 else 0))))⟩
def cuts64_6 : Cuts := ⟨5,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 22542851 else 0) else (if i = 2 then 45919321 else 0))) else (if i < 4 then (if i = 3 then 67828848 else 0) else (if i < 5 then (if i = 4 then 86154798 else 0) else (if i = 5 then 100000000 else 0))))⟩
def cuts64_7 : Cuts := ⟨6,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 11903038 else 0) else (if i = 2 then 30926672 else 0))) else (if i < 5 then (if i < 4 then (if i = 3 then 50833049 else 0) else (if i = 4 then 70083525 else 0)) else (if i < 6 then (if i = 5 then 86797748 else 0) else (if i = 6 then 100000000 else 0))))⟩
def cuts64_8 : Cuts := ⟨6,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 14870714 else 0) else (if i = 2 then 32960691 else 0))) else (if i < 5 then (if i < 4 then (if i = 3 then 52052199 else 0) else (if i = 4 then 70665239 else 0)) else (if i < 6 then (if i = 5 then 86976013 else 0) else (if i = 6 then 100000000 else 0))))⟩
def cuts64_9 : Cuts := ⟨6,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 13050375 else 0) else (if i = 2 then 31702505 else 0))) else (if i < 5 then (if i < 4 then (if i = 3 then 51313616 else 0) else (if i = 4 then 70336346 else 0)) else (if i < 6 then (if i = 5 then 86891802 else 0) else (if i = 6 then 100000000 else 0))))⟩
def cuts64_10 : Cuts := ⟨6,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 13005980 else 0) else (if i = 2 then 31661294 else 0))) else (if i < 5 then (if i < 4 then (if i = 3 then 51288808 else 0) else (if i = 4 then 70329304 else 0)) else (if i < 6 then (if i = 5 then 86893976 else 0) else (if i = 6 then 100000000 else 0))))⟩
def cuts64_11 : Cuts := ⟨6,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 15518480 else 0) else (if i = 2 then 33388482 else 0))) else (if i < 5 then (if i < 4 then (if i = 3 then 52316324 else 0) else (if i = 4 then 70809202 else 0)) else (if i < 6 then (if i = 5 then 87034275 else 0) else (if i = 6 then 100000000 else 0))))⟩
def cuts64_12 : Cuts := ⟨6,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 15956237 else 0) else (if i = 2 then 33696283 else 0))) else (if i < 5 then (if i < 4 then (if i = 3 then 52510027 else 0) else (if i = 4 then 70910208 else 0)) else (if i < 6 then (if i = 5 then 87070528 else 0) else (if i = 6 then 100000000 else 0))))⟩
def cuts64_13 : Cuts := ⟨6,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 13855168 else 0) else (if i = 2 then 32230802 else 0))) else (if i < 5 then (if i < 4 then (if i = 3 then 51630162 else 0) else (if i = 4 then 70498862 else 0)) else (if i < 6 then (if i = 5 then 86952344 else 0) else (if i = 6 then 100000000 else 0))))⟩
def cuts64_14 : Cuts := ⟨5,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 19026681 else 0) else (if i = 2 then 43864439 else 0))) else (if i < 4 then (if i = 3 then 66945573 else 0) else (if i < 5 then (if i = 4 then 85951288 else 0) else (if i = 5 then 100000000 else 0))))⟩
def cuts64_15 : Cuts := ⟨6,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 12181030 else 0) else (if i = 2 then 31062543 else 0))) else (if i < 5 then (if i < 4 then (if i = 3 then 50929987 else 0) else (if i = 4 then 70174319 else 0)) else (if i < 6 then (if i = 5 then 86861322 else 0) else (if i = 6 then 100000000 else 0))))⟩
def cuts64_0 : Cuts := ⟨3,100000000,fun i => (if i < 2 then (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 35506905 else 0)) else (if i < 3 then (if i = 2 then 78701009 else 0) else (if i = 3 then 100000000 else 0)))⟩
def cuts65_0 : Cuts := ⟨6,100000000,fun i => (if i < 3 then (if i < 1 then (if i = 0 then 0 else 0) else (if i < 2 then (if i = 1 then 14182894 else 0) else (if i = 2 then 32835179 else 0))) else (if i < 5 then (if i < 4 then (if i = 3 then 52323725 else 0) else (if i = 4 then 70941449 else 0)) else (if i < 6 then (if i = 5 then 87013595 else 0) else (if i = 6 then 100000000 else 0))))⟩
def at27 (l : ℕ) : Cuts := (if l = 1 then cuts27_1 else (square 1))
def at28 (l : ℕ) : Cuts := (if l = 1 then cuts28_1 else (square 1))
def at29 (l : ℕ) : Cuts := (if l = 1 then cuts29_1 else (square 1))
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
def at52 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts52_1 else (square 1)) else (if l = 2 then cuts52_2 else (square 1)))
def at53 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts53_1 else (square 1)) else (if l = 2 then cuts53_2 else (square 1)))
def at54 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts54_1 else (square 1)) else (if l = 2 then cuts54_2 else (square 1)))
def at55 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts55_1 else (square 1)) else (if l = 2 then cuts55_2 else (square 1)))
def at56 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts56_1 else (square 1)) else (if l = 2 then cuts56_2 else (square 1)))
def at57 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts57_1 else (square 1)) else (if l = 2 then cuts57_2 else (square 1)))
def at58 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts58_1 else (square 1)) else (if l = 2 then cuts58_2 else (square 1)))
def at59 (l : ℕ) : Cuts := (if l < 1 then (if l = 0 then cuts59_0 else (square 1)) else (if l < 2 then (if l = 1 then cuts59_1 else (square 1)) else (if l = 2 then cuts59_2 else (square 1))))
def at60 (l : ℕ) : Cuts := (if l < 1 then (if l = 0 then cuts60_0 else (square 1)) else (if l < 2 then (if l = 1 then cuts60_1 else (square 1)) else (if l = 2 then cuts60_2 else (square 1))))
def at61 (l : ℕ) : Cuts := (if l < 2 then (if l < 1 then (if l = 0 then cuts61_0 else (square 1)) else (if l = 1 then cuts61_1 else (square 1))) else (if l < 3 then (if l = 2 then cuts61_2 else (square 1)) else (if l = 3 then cuts61_3 else (square 1))))
def at62 (l : ℕ) : Cuts := (if l < 2 then (if l < 1 then (if l = 0 then cuts62_0 else (square 1)) else (if l = 1 then cuts62_1 else (square 1))) else (if l < 3 then (if l = 2 then cuts62_2 else (square 1)) else (if l = 3 then cuts62_3 else (square 1))))
def at63 (l : ℕ) : Cuts := (if l < 3 then (if l < 1 then (if l = 0 then cuts63_0 else (square 1)) else (if l < 2 then (if l = 1 then cuts63_1 else (square 1)) else (if l = 2 then cuts63_2 else (square 1)))) else (if l < 4 then (if l = 3 then cuts63_3 else (square 1)) else (if l < 5 then (if l = 4 then cuts63_4 else (square 1)) else (if l = 5 then cuts63_5 else (square 1)))))
def at64 (l : ℕ) : Cuts := (if l < 8 then (if l < 4 then (if l < 2 then (if l = 0 then cuts64_0 else (square 1)) else (if l < 3 then (if l = 2 then cuts64_2 else (square 1)) else (if l = 3 then cuts64_3 else (square 1)))) else (if l < 6 then (if l < 5 then (if l = 4 then cuts64_4 else (square 1)) else (if l = 5 then cuts64_5 else (square 1))) else (if l < 7 then (if l = 6 then cuts64_6 else (square 1)) else (if l = 7 then cuts64_7 else (square 1))))) else (if l < 12 then (if l < 10 then (if l < 9 then (if l = 8 then cuts64_8 else (square 1)) else (if l = 9 then cuts64_9 else (square 1))) else (if l < 11 then (if l = 10 then cuts64_10 else (square 1)) else (if l = 11 then cuts64_11 else (square 1)))) else (if l < 14 then (if l < 13 then (if l = 12 then cuts64_12 else (square 1)) else (if l = 13 then cuts64_13 else (square 1))) else (if l < 15 then (if l = 14 then cuts64_14 else (square 1)) else (if l = 15 then cuts64_15 else (square 1))))))
def at65 (l : ℕ) : Cuts := (if l = 0 then cuts65_0 else (square 1))
def cuts (t l : ℕ) : Cuts := (if t < 46 then (if t < 36 then (if t < 31 then (if t < 29 then (if t < 28 then (if t = 27 then at27 l else (square 1)) else (if t = 28 then at28 l else (square 1))) else (if t < 30 then (if t = 29 then at29 l else (square 1)) else (if t = 30 then at30 l else (square 1)))) else (if t < 33 then (if t < 32 then (if t = 31 then at31 l else (square 1)) else (if t = 32 then at32 l else (square 1))) else (if t < 34 then (if t = 33 then at33 l else (square 1)) else (if t < 35 then (if t = 34 then at34 l else (square 1)) else (if t = 35 then at35 l else (square 1)))))) else (if t < 41 then (if t < 38 then (if t < 37 then (if t = 36 then at36 l else (square 1)) else (if t = 37 then at37 l else (square 1))) else (if t < 39 then (if t = 38 then at38 l else (square 1)) else (if t < 40 then (if t = 39 then at39 l else (square 1)) else (if t = 40 then at40 l else (square 1))))) else (if t < 43 then (if t < 42 then (if t = 41 then at41 l else (square 1)) else (if t = 42 then at42 l else (square 1))) else (if t < 44 then (if t = 43 then at43 l else (square 1)) else (if t < 45 then (if t = 44 then at44 l else (square 1)) else (if t = 45 then at45 l else (square 1))))))) else (if t < 56 then (if t < 51 then (if t < 48 then (if t < 47 then (if t = 46 then at46 l else (square 1)) else (if t = 47 then at47 l else (square 1))) else (if t < 49 then (if t = 48 then at48 l else (square 1)) else (if t < 50 then (if t = 49 then at49 l else (square 1)) else (if t = 50 then at50 l else (square 1))))) else (if t < 53 then (if t < 52 then (if t = 51 then at51 l else (square 1)) else (if t = 52 then at52 l else (square 1))) else (if t < 54 then (if t = 53 then at53 l else (square 1)) else (if t < 55 then (if t = 54 then at54 l else (square 1)) else (if t = 55 then at55 l else (square 1)))))) else (if t < 61 then (if t < 58 then (if t < 57 then (if t = 56 then at56 l else (square 1)) else (if t = 57 then at57 l else (square 1))) else (if t < 59 then (if t = 58 then at58 l else (square 1)) else (if t < 60 then (if t = 59 then at59 l else (square 1)) else (if t = 60 then at60 l else (square 1))))) else (if t < 63 then (if t < 62 then (if t = 61 then at61 l else (square 1)) else (if t = 62 then at62 l else (square 1))) else (if t < 64 then (if t = 63 then at63 l else (square 1)) else (if t < 65 then (if t = 64 then at64 l else (square 1)) else (if t = 65 then at65 l else (square 1))))))))
end TreeAudit.Fixed66

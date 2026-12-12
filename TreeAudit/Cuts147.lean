import TreeAudit.GridVerify
import TreeAudit.Mass147

/-! Compact interval endpoints. Grid acceptance is a separate kernel check. -/
namespace TreeAudit.Fixed147
open TreeAudit.GridCalc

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
def cuts80_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts81_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts82_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts83_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts84_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts85_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts86_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts87_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts88_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts89_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts90_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts91_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts92_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts93_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts94_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts95_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts96_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts97_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts98_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts99_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts100_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts101_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts102_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts103_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts104_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts105_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts106_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts107_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts108_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts109_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts110_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts110_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts111_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts111_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts112_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts112_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts113_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts113_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts114_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts114_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts115_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts115_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts116_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts116_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts117_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts117_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts118_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts118_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts119_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts119_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts120_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts120_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts121_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts121_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts122_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts122_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts123_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts123_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts124_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts124_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts125_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts125_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts126_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts126_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts127_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts127_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts128_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts128_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts129_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts129_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts130_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts130_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts131_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts131_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts132_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts132_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts133_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts133_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts134_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts134_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts135_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts135_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts135_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts136_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts136_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts136_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts137_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts137_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts137_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts138_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts138_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts138_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts139_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts139_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts139_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts140_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts140_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts140_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts141_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts141_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts141_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts142_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts142_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts142_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts142_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts143_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts143_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts143_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts143_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts144_1 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts144_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts144_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts144_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts144_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts144_6 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_2 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_3 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_4 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_5 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_6 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_7 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_8 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_9 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_10 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_11 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_12 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_13 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts145_14 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
def cuts146_0 : Cuts := ⟨1,100000000,fun i => (if i < 1 then (if i = 0 then 0 else 0) else (if i = 1 then 100000000 else 0))⟩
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
def at79 (l : ℕ) : Cuts := (if l = 1 then cuts79_1 else (square 1))
def at80 (l : ℕ) : Cuts := (if l = 1 then cuts80_1 else (square 1))
def at81 (l : ℕ) : Cuts := (if l = 1 then cuts81_1 else (square 1))
def at82 (l : ℕ) : Cuts := (if l = 1 then cuts82_1 else (square 1))
def at83 (l : ℕ) : Cuts := (if l = 1 then cuts83_1 else (square 1))
def at84 (l : ℕ) : Cuts := (if l = 1 then cuts84_1 else (square 1))
def at85 (l : ℕ) : Cuts := (if l = 1 then cuts85_1 else (square 1))
def at86 (l : ℕ) : Cuts := (if l = 1 then cuts86_1 else (square 1))
def at87 (l : ℕ) : Cuts := (if l = 1 then cuts87_1 else (square 1))
def at88 (l : ℕ) : Cuts := (if l = 1 then cuts88_1 else (square 1))
def at89 (l : ℕ) : Cuts := (if l = 1 then cuts89_1 else (square 1))
def at90 (l : ℕ) : Cuts := (if l = 1 then cuts90_1 else (square 1))
def at91 (l : ℕ) : Cuts := (if l = 1 then cuts91_1 else (square 1))
def at92 (l : ℕ) : Cuts := (if l = 1 then cuts92_1 else (square 1))
def at93 (l : ℕ) : Cuts := (if l = 1 then cuts93_1 else (square 1))
def at94 (l : ℕ) : Cuts := (if l = 1 then cuts94_1 else (square 1))
def at95 (l : ℕ) : Cuts := (if l = 1 then cuts95_1 else (square 1))
def at96 (l : ℕ) : Cuts := (if l = 1 then cuts96_1 else (square 1))
def at97 (l : ℕ) : Cuts := (if l = 1 then cuts97_1 else (square 1))
def at98 (l : ℕ) : Cuts := (if l = 1 then cuts98_1 else (square 1))
def at99 (l : ℕ) : Cuts := (if l = 1 then cuts99_1 else (square 1))
def at100 (l : ℕ) : Cuts := (if l = 1 then cuts100_1 else (square 1))
def at101 (l : ℕ) : Cuts := (if l = 1 then cuts101_1 else (square 1))
def at102 (l : ℕ) : Cuts := (if l = 1 then cuts102_1 else (square 1))
def at103 (l : ℕ) : Cuts := (if l = 1 then cuts103_1 else (square 1))
def at104 (l : ℕ) : Cuts := (if l = 1 then cuts104_1 else (square 1))
def at105 (l : ℕ) : Cuts := (if l = 1 then cuts105_1 else (square 1))
def at106 (l : ℕ) : Cuts := (if l = 1 then cuts106_1 else (square 1))
def at107 (l : ℕ) : Cuts := (if l = 1 then cuts107_1 else (square 1))
def at108 (l : ℕ) : Cuts := (if l = 1 then cuts108_1 else (square 1))
def at109 (l : ℕ) : Cuts := (if l = 1 then cuts109_1 else (square 1))
def at110 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts110_1 else (square 1)) else (if l = 2 then cuts110_2 else (square 1)))
def at111 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts111_1 else (square 1)) else (if l = 2 then cuts111_2 else (square 1)))
def at112 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts112_1 else (square 1)) else (if l = 2 then cuts112_2 else (square 1)))
def at113 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts113_1 else (square 1)) else (if l = 2 then cuts113_2 else (square 1)))
def at114 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts114_1 else (square 1)) else (if l = 2 then cuts114_2 else (square 1)))
def at115 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts115_1 else (square 1)) else (if l = 2 then cuts115_2 else (square 1)))
def at116 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts116_1 else (square 1)) else (if l = 2 then cuts116_2 else (square 1)))
def at117 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts117_1 else (square 1)) else (if l = 2 then cuts117_2 else (square 1)))
def at118 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts118_1 else (square 1)) else (if l = 2 then cuts118_2 else (square 1)))
def at119 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts119_1 else (square 1)) else (if l = 2 then cuts119_2 else (square 1)))
def at120 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts120_1 else (square 1)) else (if l = 2 then cuts120_2 else (square 1)))
def at121 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts121_1 else (square 1)) else (if l = 2 then cuts121_2 else (square 1)))
def at122 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts122_1 else (square 1)) else (if l = 2 then cuts122_2 else (square 1)))
def at123 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts123_1 else (square 1)) else (if l = 2 then cuts123_2 else (square 1)))
def at124 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts124_1 else (square 1)) else (if l = 2 then cuts124_2 else (square 1)))
def at125 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts125_1 else (square 1)) else (if l = 2 then cuts125_2 else (square 1)))
def at126 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts126_1 else (square 1)) else (if l = 2 then cuts126_2 else (square 1)))
def at127 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts127_1 else (square 1)) else (if l = 2 then cuts127_2 else (square 1)))
def at128 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts128_1 else (square 1)) else (if l = 2 then cuts128_2 else (square 1)))
def at129 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts129_1 else (square 1)) else (if l = 2 then cuts129_2 else (square 1)))
def at130 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts130_1 else (square 1)) else (if l = 2 then cuts130_2 else (square 1)))
def at131 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts131_1 else (square 1)) else (if l = 2 then cuts131_2 else (square 1)))
def at132 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts132_1 else (square 1)) else (if l = 2 then cuts132_2 else (square 1)))
def at133 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts133_1 else (square 1)) else (if l = 2 then cuts133_2 else (square 1)))
def at134 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts134_1 else (square 1)) else (if l = 2 then cuts134_2 else (square 1)))
def at135 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts135_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts135_2 else (square 1)) else (if l = 3 then cuts135_3 else (square 1))))
def at136 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts136_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts136_2 else (square 1)) else (if l = 3 then cuts136_3 else (square 1))))
def at137 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts137_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts137_2 else (square 1)) else (if l = 3 then cuts137_3 else (square 1))))
def at138 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts138_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts138_2 else (square 1)) else (if l = 3 then cuts138_3 else (square 1))))
def at139 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts139_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts139_2 else (square 1)) else (if l = 3 then cuts139_3 else (square 1))))
def at140 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts140_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts140_2 else (square 1)) else (if l = 3 then cuts140_3 else (square 1))))
def at141 (l : ℕ) : Cuts := (if l < 2 then (if l = 1 then cuts141_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts141_2 else (square 1)) else (if l = 3 then cuts141_3 else (square 1))))
def at142 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts142_1 else (square 1)) else (if l = 2 then cuts142_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts142_3 else (square 1)) else (if l = 4 then cuts142_4 else (square 1))))
def at143 (l : ℕ) : Cuts := (if l < 3 then (if l < 2 then (if l = 1 then cuts143_1 else (square 1)) else (if l = 2 then cuts143_2 else (square 1))) else (if l < 4 then (if l = 3 then cuts143_3 else (square 1)) else (if l = 4 then cuts143_4 else (square 1))))
def at144 (l : ℕ) : Cuts := (if l < 4 then (if l < 2 then (if l = 1 then cuts144_1 else (square 1)) else (if l < 3 then (if l = 2 then cuts144_2 else (square 1)) else (if l = 3 then cuts144_3 else (square 1)))) else (if l < 5 then (if l = 4 then cuts144_4 else (square 1)) else (if l < 6 then (if l = 5 then cuts144_5 else (square 1)) else (if l = 6 then cuts144_6 else (square 1)))))
def at145 (l : ℕ) : Cuts := (if l < 8 then (if l < 5 then (if l < 3 then (if l = 2 then cuts145_2 else (square 1)) else (if l < 4 then (if l = 3 then cuts145_3 else (square 1)) else (if l = 4 then cuts145_4 else (square 1)))) else (if l < 6 then (if l = 5 then cuts145_5 else (square 1)) else (if l < 7 then (if l = 6 then cuts145_6 else (square 1)) else (if l = 7 then cuts145_7 else (square 1))))) else (if l < 11 then (if l < 9 then (if l = 8 then cuts145_8 else (square 1)) else (if l < 10 then (if l = 9 then cuts145_9 else (square 1)) else (if l = 10 then cuts145_10 else (square 1)))) else (if l < 13 then (if l < 12 then (if l = 11 then cuts145_11 else (square 1)) else (if l = 12 then cuts145_12 else (square 1))) else (if l < 14 then (if l = 13 then cuts145_13 else (square 1)) else (if l = 14 then cuts145_14 else (square 1))))))
def at146 (l : ℕ) : Cuts := (if l = 0 then cuts146_0 else (square 1))
def cuts (t l : ℕ) : Cuts := (if t < 102 then (if t < 80 then (if t < 69 then (if t < 63 then (if t < 60 then (if t < 59 then (if t = 58 then at58 l else (square 1)) else (if t = 59 then at59 l else (square 1))) else (if t < 61 then (if t = 60 then at60 l else (square 1)) else (if t < 62 then (if t = 61 then at61 l else (square 1)) else (if t = 62 then at62 l else (square 1))))) else (if t < 66 then (if t < 64 then (if t = 63 then at63 l else (square 1)) else (if t < 65 then (if t = 64 then at64 l else (square 1)) else (if t = 65 then at65 l else (square 1)))) else (if t < 67 then (if t = 66 then at66 l else (square 1)) else (if t < 68 then (if t = 67 then at67 l else (square 1)) else (if t = 68 then at68 l else (square 1)))))) else (if t < 74 then (if t < 71 then (if t < 70 then (if t = 69 then at69 l else (square 1)) else (if t = 70 then at70 l else (square 1))) else (if t < 72 then (if t = 71 then at71 l else (square 1)) else (if t < 73 then (if t = 72 then at72 l else (square 1)) else (if t = 73 then at73 l else (square 1))))) else (if t < 77 then (if t < 75 then (if t = 74 then at74 l else (square 1)) else (if t < 76 then (if t = 75 then at75 l else (square 1)) else (if t = 76 then at76 l else (square 1)))) else (if t < 78 then (if t = 77 then at77 l else (square 1)) else (if t < 79 then (if t = 78 then at78 l else (square 1)) else (if t = 79 then at79 l else (square 1))))))) else (if t < 91 then (if t < 85 then (if t < 82 then (if t < 81 then (if t = 80 then at80 l else (square 1)) else (if t = 81 then at81 l else (square 1))) else (if t < 83 then (if t = 82 then at82 l else (square 1)) else (if t < 84 then (if t = 83 then at83 l else (square 1)) else (if t = 84 then at84 l else (square 1))))) else (if t < 88 then (if t < 86 then (if t = 85 then at85 l else (square 1)) else (if t < 87 then (if t = 86 then at86 l else (square 1)) else (if t = 87 then at87 l else (square 1)))) else (if t < 89 then (if t = 88 then at88 l else (square 1)) else (if t < 90 then (if t = 89 then at89 l else (square 1)) else (if t = 90 then at90 l else (square 1)))))) else (if t < 96 then (if t < 93 then (if t < 92 then (if t = 91 then at91 l else (square 1)) else (if t = 92 then at92 l else (square 1))) else (if t < 94 then (if t = 93 then at93 l else (square 1)) else (if t < 95 then (if t = 94 then at94 l else (square 1)) else (if t = 95 then at95 l else (square 1))))) else (if t < 99 then (if t < 97 then (if t = 96 then at96 l else (square 1)) else (if t < 98 then (if t = 97 then at97 l else (square 1)) else (if t = 98 then at98 l else (square 1)))) else (if t < 100 then (if t = 99 then at99 l else (square 1)) else (if t < 101 then (if t = 100 then at100 l else (square 1)) else (if t = 101 then at101 l else (square 1)))))))) else (if t < 124 then (if t < 113 then (if t < 107 then (if t < 104 then (if t < 103 then (if t = 102 then at102 l else (square 1)) else (if t = 103 then at103 l else (square 1))) else (if t < 105 then (if t = 104 then at104 l else (square 1)) else (if t < 106 then (if t = 105 then at105 l else (square 1)) else (if t = 106 then at106 l else (square 1))))) else (if t < 110 then (if t < 108 then (if t = 107 then at107 l else (square 1)) else (if t < 109 then (if t = 108 then at108 l else (square 1)) else (if t = 109 then at109 l else (square 1)))) else (if t < 111 then (if t = 110 then at110 l else (square 1)) else (if t < 112 then (if t = 111 then at111 l else (square 1)) else (if t = 112 then at112 l else (square 1)))))) else (if t < 118 then (if t < 115 then (if t < 114 then (if t = 113 then at113 l else (square 1)) else (if t = 114 then at114 l else (square 1))) else (if t < 116 then (if t = 115 then at115 l else (square 1)) else (if t < 117 then (if t = 116 then at116 l else (square 1)) else (if t = 117 then at117 l else (square 1))))) else (if t < 121 then (if t < 119 then (if t = 118 then at118 l else (square 1)) else (if t < 120 then (if t = 119 then at119 l else (square 1)) else (if t = 120 then at120 l else (square 1)))) else (if t < 122 then (if t = 121 then at121 l else (square 1)) else (if t < 123 then (if t = 122 then at122 l else (square 1)) else (if t = 123 then at123 l else (square 1))))))) else (if t < 135 then (if t < 129 then (if t < 126 then (if t < 125 then (if t = 124 then at124 l else (square 1)) else (if t = 125 then at125 l else (square 1))) else (if t < 127 then (if t = 126 then at126 l else (square 1)) else (if t < 128 then (if t = 127 then at127 l else (square 1)) else (if t = 128 then at128 l else (square 1))))) else (if t < 132 then (if t < 130 then (if t = 129 then at129 l else (square 1)) else (if t < 131 then (if t = 130 then at130 l else (square 1)) else (if t = 131 then at131 l else (square 1)))) else (if t < 133 then (if t = 132 then at132 l else (square 1)) else (if t < 134 then (if t = 133 then at133 l else (square 1)) else (if t = 134 then at134 l else (square 1)))))) else (if t < 141 then (if t < 138 then (if t < 136 then (if t = 135 then at135 l else (square 1)) else (if t < 137 then (if t = 136 then at136 l else (square 1)) else (if t = 137 then at137 l else (square 1)))) else (if t < 139 then (if t = 138 then at138 l else (square 1)) else (if t < 140 then (if t = 139 then at139 l else (square 1)) else (if t = 140 then at140 l else (square 1))))) else (if t < 144 then (if t < 142 then (if t = 141 then at141 l else (square 1)) else (if t < 143 then (if t = 142 then at142 l else (square 1)) else (if t = 143 then at143 l else (square 1)))) else (if t < 145 then (if t = 144 then at144 l else (square 1)) else (if t < 146 then (if t = 145 then at145 l else (square 1)) else (if t = 146 then at146 l else (square 1)))))))))
end TreeAudit.Fixed147

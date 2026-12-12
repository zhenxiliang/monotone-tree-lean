import TreeAudit.Cuts63
import TreeAudit.TauReverse
namespace TreeAudit.Fixed63
open TreeAudit.TauCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col61_11 : column data initData cuts 61 11 = true := from_reverse (by decide +kernel) (by decide +kernel)
end TreeAudit.Fixed63

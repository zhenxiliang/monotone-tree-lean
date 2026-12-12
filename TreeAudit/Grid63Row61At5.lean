import TreeAudit.Cuts63
import TreeAudit.GridParts
namespace TreeAudit.Fixed63
open TreeAudit.TauCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col61_5 : column data initData cuts 61 5 = true := by decide +kernel
end TreeAudit.Fixed63

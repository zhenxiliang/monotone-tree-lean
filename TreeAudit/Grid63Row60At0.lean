import TreeAudit.Cuts63
import TreeAudit.GridParts
namespace TreeAudit.Fixed63
open TreeAudit.TauCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col60_0 : column data initData cuts 60 0 = true := by decide +kernel
theorem col60_1 : column data initData cuts 60 1 = true := by decide +kernel
end TreeAudit.Fixed63

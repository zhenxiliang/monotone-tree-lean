import TreeAudit.Cuts63
import TreeAudit.GridParts
namespace TreeAudit.Fixed63
open TreeAudit.TauCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col60_3 : column data initData cuts 60 3 = true := by decide +kernel
end TreeAudit.Fixed63

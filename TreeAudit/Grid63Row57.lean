import TreeAudit.Cuts63
import TreeAudit.GridParts
namespace TreeAudit.Fixed63
open TreeAudit.TauCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row57 : row data initData cuts 57 = true := by decide +kernel
theorem row58 : row data initData cuts 58 = true := by decide +kernel
end TreeAudit.Fixed63

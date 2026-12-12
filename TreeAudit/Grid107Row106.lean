import TreeAudit.Cuts107
import TreeAudit.GridParts
namespace TreeAudit.Fixed107
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row106 : row data initData cuts 106 = true := by decide +kernel
end TreeAudit.Fixed107

import TreeAudit.Cuts66
import TreeAudit.GridParts
namespace TreeAudit.Fixed66
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row65 : row data initData cuts 65 = true := by decide +kernel
end TreeAudit.Fixed66

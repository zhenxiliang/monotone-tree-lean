import TreeAudit.Cuts87
import TreeAudit.GridParts
namespace TreeAudit.Fixed87
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row84 : row data initData cuts 84 = true := by decide +kernel
end TreeAudit.Fixed87

import TreeAudit.Cuts87
import TreeAudit.GridParts
namespace TreeAudit.Fixed87
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row86 : row data initData cuts 86 = true := by decide +kernel
end TreeAudit.Fixed87

import TreeAudit.Cuts97
import TreeAudit.GridParts
namespace TreeAudit.Fixed97
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row94 : row data initData cuts 94 = true := by decide +kernel
end TreeAudit.Fixed97

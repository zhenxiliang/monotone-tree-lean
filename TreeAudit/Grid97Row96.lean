import TreeAudit.Cuts97
import TreeAudit.GridParts
namespace TreeAudit.Fixed97
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row96 : row data initData cuts 96 = true := by decide +kernel
end TreeAudit.Fixed97

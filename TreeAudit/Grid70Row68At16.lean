import TreeAudit.Cuts70
import TreeAudit.GridParts
namespace TreeAudit.Fixed70
open TreeAudit.GridCalc
set_option maxHeartbeats 200000000
set_option maxRecDepth 42000
theorem col68_16 : column data initData cuts 68 16 = true := by decide +kernel
end TreeAudit.Fixed70

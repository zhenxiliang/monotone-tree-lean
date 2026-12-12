import TreeAudit.Cuts70
import TreeAudit.GridRows
namespace TreeAudit.Fixed70
open TreeAudit.GridCalc
set_option maxHeartbeats 200000000
set_option maxRecDepth 42000
theorem row64 : row data initData cuts 64 = true := by decide +kernel
theorem row65 : row data initData cuts 65 = true := by decide +kernel
end TreeAudit.Fixed70

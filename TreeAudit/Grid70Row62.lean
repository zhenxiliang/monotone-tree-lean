import TreeAudit.Cuts70
import TreeAudit.GridRows
namespace TreeAudit.Fixed70
open TreeAudit.GridCalc
set_option maxHeartbeats 200000000
set_option maxRecDepth 42000
theorem row62 : row data initData cuts 62 = true := by decide +kernel
theorem row63 : row data initData cuts 63 = true := by decide +kernel
end TreeAudit.Fixed70

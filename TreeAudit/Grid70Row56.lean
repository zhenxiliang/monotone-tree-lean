import TreeAudit.Cuts70
import TreeAudit.GridRows
namespace TreeAudit.Fixed70
open TreeAudit.GridCalc
set_option maxHeartbeats 200000000
set_option maxRecDepth 42000
theorem row56 : row data initData cuts 56 = true := by decide +kernel
theorem row57 : row data initData cuts 57 = true := by decide +kernel
theorem row58 : row data initData cuts 58 = true := by decide +kernel
theorem row59 : row data initData cuts 59 = true := by decide +kernel
end TreeAudit.Fixed70

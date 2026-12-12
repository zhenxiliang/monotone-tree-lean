import TreeAudit.Cuts70
import TreeAudit.GridRows
namespace TreeAudit.Fixed70
open TreeAudit.GridCalc
set_option maxHeartbeats 200000000
set_option maxRecDepth 42000
theorem row45 : row data initData cuts 45 = true := by decide +kernel
theorem row46 : row data initData cuts 46 = true := by decide +kernel
theorem row47 : row data initData cuts 47 = true := by decide +kernel
theorem row48 : row data initData cuts 48 = true := by decide +kernel
theorem row49 : row data initData cuts 49 = true := by decide +kernel
theorem row50 : row data initData cuts 50 = true := by decide +kernel
end TreeAudit.Fixed70

import TreeAudit.Cuts70
import TreeAudit.GridRows
namespace TreeAudit.Fixed70
open TreeAudit.GridCalc
set_option maxHeartbeats 200000000
set_option maxRecDepth 42000
theorem row51 : row data initData cuts 51 = true := by decide +kernel
theorem row52 : row data initData cuts 52 = true := by decide +kernel
theorem row53 : row data initData cuts 53 = true := by decide +kernel
theorem row54 : row data initData cuts 54 = true := by decide +kernel
theorem row55 : row data initData cuts 55 = true := by decide +kernel
end TreeAudit.Fixed70

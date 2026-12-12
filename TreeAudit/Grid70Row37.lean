import TreeAudit.Cuts70
import TreeAudit.GridRows
namespace TreeAudit.Fixed70
open TreeAudit.GridCalc
set_option maxHeartbeats 200000000
set_option maxRecDepth 42000
theorem row37 : row data initData cuts 37 = true := by decide +kernel
theorem row38 : row data initData cuts 38 = true := by decide +kernel
theorem row39 : row data initData cuts 39 = true := by decide +kernel
theorem row40 : row data initData cuts 40 = true := by decide +kernel
theorem row41 : row data initData cuts 41 = true := by decide +kernel
theorem row42 : row data initData cuts 42 = true := by decide +kernel
theorem row43 : row data initData cuts 43 = true := by decide +kernel
theorem row44 : row data initData cuts 44 = true := by decide +kernel
end TreeAudit.Fixed70

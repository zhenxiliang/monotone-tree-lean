import TreeAudit.Cuts70
import TreeAudit.GridRows
namespace TreeAudit.Fixed70
open TreeAudit.GridCalc
set_option maxHeartbeats 200000000
set_option maxRecDepth 42000
theorem row29 : row data initData cuts 29 = true := by decide +kernel
theorem row30 : row data initData cuts 30 = true := by decide +kernel
theorem row31 : row data initData cuts 31 = true := by decide +kernel
theorem row32 : row data initData cuts 32 = true := by decide +kernel
theorem row33 : row data initData cuts 33 = true := by decide +kernel
theorem row34 : row data initData cuts 34 = true := by decide +kernel
theorem row35 : row data initData cuts 35 = true := by decide +kernel
theorem row36 : row data initData cuts 36 = true := by decide +kernel
end TreeAudit.Fixed70

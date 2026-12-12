import TreeAudit.Cuts83
import TreeAudit.GridParts
namespace TreeAudit.Fixed83
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row75 : row data initData cuts 75 = true := by decide +kernel
theorem row76 : row data initData cuts 76 = true := by decide +kernel
theorem row77 : row data initData cuts 77 = true := by decide +kernel
theorem row78 : row data initData cuts 78 = true := by decide +kernel
theorem row79 : row data initData cuts 79 = true := by decide +kernel
theorem row80 : row data initData cuts 80 = true := by decide +kernel
end TreeAudit.Fixed83

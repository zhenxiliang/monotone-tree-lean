import TreeAudit.Cuts90
import TreeAudit.GridParts
namespace TreeAudit.Fixed90
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row80 : row data initData cuts 80 = true := by decide +kernel
theorem row81 : row data initData cuts 81 = true := by decide +kernel
theorem row82 : row data initData cuts 82 = true := by decide +kernel
theorem row83 : row data initData cuts 83 = true := by decide +kernel
theorem row84 : row data initData cuts 84 = true := by decide +kernel
theorem row85 : row data initData cuts 85 = true := by decide +kernel
theorem row86 : row data initData cuts 86 = true := by decide +kernel
end TreeAudit.Fixed90

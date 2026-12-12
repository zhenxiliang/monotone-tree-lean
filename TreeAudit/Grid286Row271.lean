import TreeAudit.Cuts286
import TreeAudit.CommonDone
namespace TreeAudit.Fixed286
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row271 : row data initData cuts 271 = true := by decide +kernel
theorem row272 : row data initData cuts 272 = true := by decide +kernel
theorem row273 : row data initData cuts 273 = true := by decide +kernel
theorem row274 : row data initData cuts 274 = true := by decide +kernel
theorem row275 : row data initData cuts 275 = true := by decide +kernel
end TreeAudit.Fixed286

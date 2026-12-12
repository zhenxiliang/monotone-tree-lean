import TreeAudit.Cuts266
import TreeAudit.CommonDone
namespace TreeAudit.Fixed266
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row242 : row data initData cuts 242 = true := by decide +kernel
theorem row243 : row data initData cuts 243 = true := by decide +kernel
theorem row244 : row data initData cuts 244 = true := by decide +kernel
theorem row245 : row data initData cuts 245 = true := by decide +kernel
theorem row246 : row data initData cuts 246 = true := by decide +kernel
end TreeAudit.Fixed266

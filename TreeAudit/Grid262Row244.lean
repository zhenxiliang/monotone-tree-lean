import TreeAudit.Cuts262
import TreeAudit.CommonDone
namespace TreeAudit.Fixed262
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row244 : row data initData cuts 244 = true := by decide +kernel
theorem row245 : row data initData cuts 245 = true := by decide +kernel
theorem row246 : row data initData cuts 246 = true := by decide +kernel
theorem row247 : row data initData cuts 247 = true := by decide +kernel
theorem row248 : row data initData cuts 248 = true := by decide +kernel
end TreeAudit.Fixed262

import TreeAudit.Cuts259
import TreeAudit.CommonDone
namespace TreeAudit.Fixed259
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row245 : row data initData cuts 245 = true := by decide +kernel
theorem row246 : row data initData cuts 246 = true := by decide +kernel
theorem row247 : row data initData cuts 247 = true := by decide +kernel
theorem row248 : row data initData cuts 248 = true := by decide +kernel
theorem row249 : row data initData cuts 249 = true := by decide +kernel
end TreeAudit.Fixed259

import TreeAudit.Cuts259
import TreeAudit.CommonDone
namespace TreeAudit.Fixed259
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row230 : row data initData cuts 230 = true := by decide +kernel
theorem row231 : row data initData cuts 231 = true := by decide +kernel
theorem row232 : row data initData cuts 232 = true := by decide +kernel
theorem row233 : row data initData cuts 233 = true := by decide +kernel
theorem row234 : row data initData cuts 234 = true := by decide +kernel
end TreeAudit.Fixed259

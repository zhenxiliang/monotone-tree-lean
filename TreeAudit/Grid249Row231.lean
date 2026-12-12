import TreeAudit.Cuts249
import TreeAudit.CommonDone
namespace TreeAudit.Fixed249
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row231 : row data initData cuts 231 = true := by decide +kernel
theorem row232 : row data initData cuts 232 = true := by decide +kernel
theorem row233 : row data initData cuts 233 = true := by decide +kernel
theorem row234 : row data initData cuts 234 = true := by decide +kernel
theorem row235 : row data initData cuts 235 = true := by decide +kernel
end TreeAudit.Fixed249

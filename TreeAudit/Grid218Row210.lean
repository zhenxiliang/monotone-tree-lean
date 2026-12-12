import TreeAudit.Cuts218
import TreeAudit.CommonDone
namespace TreeAudit.Fixed218
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row210 : row data initData cuts 210 = true := by decide +kernel
theorem row211 : row data initData cuts 211 = true := by decide +kernel
theorem row212 : row data initData cuts 212 = true := by decide +kernel
theorem row213 : row data initData cuts 213 = true := by decide +kernel
theorem row214 : row data initData cuts 214 = true := by decide +kernel
end TreeAudit.Fixed218

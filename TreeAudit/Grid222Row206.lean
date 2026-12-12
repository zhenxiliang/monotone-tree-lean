import TreeAudit.Cuts222
import TreeAudit.CommonDone
namespace TreeAudit.Fixed222
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row206 : row data initData cuts 206 = true := by decide +kernel
theorem row207 : row data initData cuts 207 = true := by decide +kernel
theorem row208 : row data initData cuts 208 = true := by decide +kernel
theorem row209 : row data initData cuts 209 = true := by decide +kernel
theorem row210 : row data initData cuts 210 = true := by decide +kernel
theorem row211 : row data initData cuts 211 = true := by decide +kernel
end TreeAudit.Fixed222

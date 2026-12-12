import TreeAudit.Cuts232
import TreeAudit.CommonDone
namespace TreeAudit.Fixed232
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row204 : row data initData cuts 204 = true := by decide +kernel
theorem row205 : row data initData cuts 205 = true := by decide +kernel
theorem row206 : row data initData cuts 206 = true := by decide +kernel
theorem row207 : row data initData cuts 207 = true := by decide +kernel
theorem row208 : row data initData cuts 208 = true := by decide +kernel
end TreeAudit.Fixed232

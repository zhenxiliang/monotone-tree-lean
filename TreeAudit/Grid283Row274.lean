import TreeAudit.Cuts283
import TreeAudit.CommonDone
namespace TreeAudit.Fixed283
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row274 : row data initData cuts 274 = true := by decide +kernel
theorem row275 : row data initData cuts 275 = true := by decide +kernel
theorem row276 : row data initData cuts 276 = true := by decide +kernel
theorem row277 : row data initData cuts 277 = true := by decide +kernel
theorem row278 : row data initData cuts 278 = true := by decide +kernel
end TreeAudit.Fixed283

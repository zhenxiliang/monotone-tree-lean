import TreeAudit.Cuts283
import TreeAudit.CommonDone
namespace TreeAudit.Fixed283
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row269 : row data initData cuts 269 = true := by decide +kernel
theorem row270 : row data initData cuts 270 = true := by decide +kernel
theorem row271 : row data initData cuts 271 = true := by decide +kernel
theorem row272 : row data initData cuts 272 = true := by decide +kernel
theorem row273 : row data initData cuts 273 = true := by decide +kernel
end TreeAudit.Fixed283

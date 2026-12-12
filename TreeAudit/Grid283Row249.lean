import TreeAudit.Cuts283
import TreeAudit.CommonDone
namespace TreeAudit.Fixed283
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row249 : row data initData cuts 249 = true := by decide +kernel
theorem row250 : row data initData cuts 250 = true := by decide +kernel
theorem row251 : row data initData cuts 251 = true := by decide +kernel
theorem row252 : row data initData cuts 252 = true := by decide +kernel
theorem row253 : row data initData cuts 253 = true := by decide +kernel
end TreeAudit.Fixed283

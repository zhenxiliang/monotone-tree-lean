import TreeAudit.Cuts279
import TreeAudit.CommonDone
namespace TreeAudit.Fixed279
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row265 : row data initData cuts 265 = true := by decide +kernel
theorem row266 : row data initData cuts 266 = true := by decide +kernel
theorem row267 : row data initData cuts 267 = true := by decide +kernel
theorem row268 : row data initData cuts 268 = true := by decide +kernel
theorem row269 : row data initData cuts 269 = true := by decide +kernel
end TreeAudit.Fixed279

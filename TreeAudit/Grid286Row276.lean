import TreeAudit.Cuts286
import TreeAudit.CommonDone
namespace TreeAudit.Fixed286
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row276 : row data initData cuts 276 = true := by decide +kernel
theorem row277 : row data initData cuts 277 = true := by decide +kernel
theorem row278 : row data initData cuts 278 = true := by decide +kernel
theorem row279 : row data initData cuts 279 = true := by decide +kernel
theorem row280 : row data initData cuts 280 = true := by decide +kernel
end TreeAudit.Fixed286

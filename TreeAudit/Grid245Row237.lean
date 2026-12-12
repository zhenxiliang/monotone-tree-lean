import TreeAudit.Cuts245
import TreeAudit.CommonDone
namespace TreeAudit.Fixed245
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row237 : row data initData cuts 237 = true := by decide +kernel
theorem row238 : row data initData cuts 238 = true := by decide +kernel
theorem row239 : row data initData cuts 239 = true := by decide +kernel
theorem row240 : row data initData cuts 240 = true := by decide +kernel
end TreeAudit.Fixed245

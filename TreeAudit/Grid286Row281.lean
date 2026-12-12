import TreeAudit.Cuts286
import TreeAudit.CommonDone
namespace TreeAudit.Fixed286
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row281 : row data initData cuts 281 = true := by decide +kernel
theorem row282 : row data initData cuts 282 = true := by decide +kernel
theorem row283 : row data initData cuts 283 = true := by decide +kernel
end TreeAudit.Fixed286

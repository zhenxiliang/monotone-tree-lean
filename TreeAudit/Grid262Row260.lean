import TreeAudit.Cuts262
import TreeAudit.CommonDone
namespace TreeAudit.Fixed262
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row260 : row data initData cuts 260 = true := by decide +kernel
theorem row261 : row data initData cuts 261 = true := by decide +kernel
end TreeAudit.Fixed262

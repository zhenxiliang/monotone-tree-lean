import TreeAudit.Cuts262
import TreeAudit.CommonDone
namespace TreeAudit.Fixed262
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row258 : row data initData cuts 258 = true := by decide +kernel
theorem row259 : row data initData cuts 259 = true := by decide +kernel
end TreeAudit.Fixed262

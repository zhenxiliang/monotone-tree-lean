import TreeAudit.Cuts286
import TreeAudit.CommonDone
namespace TreeAudit.Fixed286
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row284 : row data initData cuts 284 = true := by decide +kernel
theorem row285 : row data initData cuts 285 = true := by decide +kernel
end TreeAudit.Fixed286

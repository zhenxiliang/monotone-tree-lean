import TreeAudit.Cuts256
import TreeAudit.CommonDone
namespace TreeAudit.Fixed256
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row253 : row data initData cuts 253 = true := by decide +kernel
end TreeAudit.Fixed256

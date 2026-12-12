import TreeAudit.Cuts239
import TreeAudit.CommonDone
namespace TreeAudit.Fixed239
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row236 : row data initData cuts 236 = true := by decide +kernel
end TreeAudit.Fixed239

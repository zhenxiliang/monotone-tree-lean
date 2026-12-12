import TreeAudit.Cuts161
import TreeAudit.CommonDone
namespace TreeAudit.Fixed161
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row159 : row data initData cuts 159 = true := by decide +kernel
end TreeAudit.Fixed161

import TreeAudit.Cuts161
import TreeAudit.CommonDone
namespace TreeAudit.Fixed161
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row160 : row data initData cuts 160 = true := by decide +kernel
end TreeAudit.Fixed161

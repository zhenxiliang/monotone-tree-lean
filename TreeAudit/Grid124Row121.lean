import TreeAudit.Cuts124
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed124
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row121 : row data initData cuts 121 = true := by decide +kernel
end TreeAudit.Fixed124

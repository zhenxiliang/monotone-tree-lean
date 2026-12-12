import TreeAudit.Cuts117
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed117
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row116 : row data initData cuts 116 = true := by decide +kernel
end TreeAudit.Fixed117

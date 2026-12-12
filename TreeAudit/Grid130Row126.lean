import TreeAudit.Cuts130
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed130
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row126 : row data initData cuts 126 = true := by decide +kernel
theorem row127 : row data initData cuts 127 = true := by decide +kernel
end TreeAudit.Fixed130

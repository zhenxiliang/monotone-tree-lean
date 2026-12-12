import TreeAudit.Cuts130
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed130
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row128 : row data initData cuts 128 = true := by decide +kernel
theorem row129 : row data initData cuts 129 = true := by decide +kernel
end TreeAudit.Fixed130

import TreeAudit.Cuts134
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed134
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row129 : row data initData cuts 129 = true := by decide +kernel
theorem row130 : row data initData cuts 130 = true := by decide +kernel
theorem row131 : row data initData cuts 131 = true := by decide +kernel
end TreeAudit.Fixed134

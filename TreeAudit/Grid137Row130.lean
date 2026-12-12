import TreeAudit.Cuts137
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed137
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row130 : row data initData cuts 130 = true := by decide +kernel
theorem row131 : row data initData cuts 131 = true := by decide +kernel
theorem row132 : row data initData cuts 132 = true := by decide +kernel
theorem row133 : row data initData cuts 133 = true := by decide +kernel
end TreeAudit.Fixed137

import TreeAudit.Cuts117
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed117
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row111 : row data initData cuts 111 = true := by decide +kernel
theorem row112 : row data initData cuts 112 = true := by decide +kernel
theorem row113 : row data initData cuts 113 = true := by decide +kernel
theorem row114 : row data initData cuts 114 = true := by decide +kernel
end TreeAudit.Fixed117

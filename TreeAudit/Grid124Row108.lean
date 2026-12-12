import TreeAudit.Cuts124
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed124
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row108 : row data initData cuts 108 = true := by decide +kernel
theorem row109 : row data initData cuts 109 = true := by decide +kernel
theorem row110 : row data initData cuts 110 = true := by decide +kernel
theorem row111 : row data initData cuts 111 = true := by decide +kernel
theorem row112 : row data initData cuts 112 = true := by decide +kernel
theorem row113 : row data initData cuts 113 = true := by decide +kernel
theorem row114 : row data initData cuts 114 = true := by decide +kernel
theorem row115 : row data initData cuts 115 = true := by decide +kernel
end TreeAudit.Fixed124

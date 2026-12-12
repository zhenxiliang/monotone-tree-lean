import TreeAudit.Cuts140
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed140
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row104 : row data initData cuts 104 = true := by decide +kernel
theorem row105 : row data initData cuts 105 = true := by decide +kernel
theorem row106 : row data initData cuts 106 = true := by decide +kernel
theorem row107 : row data initData cuts 107 = true := by decide +kernel
theorem row108 : row data initData cuts 108 = true := by decide +kernel
theorem row109 : row data initData cuts 109 = true := by decide +kernel
theorem row110 : row data initData cuts 110 = true := by decide +kernel
theorem row111 : row data initData cuts 111 = true := by decide +kernel
end TreeAudit.Fixed140

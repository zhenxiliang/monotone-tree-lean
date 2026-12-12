import TreeAudit.Cuts137
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed137
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row101 : row data initData cuts 101 = true := by decide +kernel
theorem row102 : row data initData cuts 102 = true := by decide +kernel
theorem row103 : row data initData cuts 103 = true := by decide +kernel
theorem row104 : row data initData cuts 104 = true := by decide +kernel
theorem row105 : row data initData cuts 105 = true := by decide +kernel
theorem row106 : row data initData cuts 106 = true := by decide +kernel
theorem row107 : row data initData cuts 107 = true := by decide +kernel
theorem row108 : row data initData cuts 108 = true := by decide +kernel
end TreeAudit.Fixed137

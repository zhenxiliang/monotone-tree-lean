import TreeAudit.Cuts130
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed130
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row114 : row data initData cuts 114 = true := by decide +kernel
theorem row115 : row data initData cuts 115 = true := by decide +kernel
theorem row116 : row data initData cuts 116 = true := by decide +kernel
theorem row117 : row data initData cuts 117 = true := by decide +kernel
theorem row118 : row data initData cuts 118 = true := by decide +kernel
theorem row119 : row data initData cuts 119 = true := by decide +kernel
theorem row120 : row data initData cuts 120 = true := by decide +kernel
end TreeAudit.Fixed130

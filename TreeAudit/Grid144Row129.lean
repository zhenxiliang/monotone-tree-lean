import TreeAudit.Cuts144
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed144
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row129 : row data initData cuts 129 = true := by decide +kernel
theorem row130 : row data initData cuts 130 = true := by decide +kernel
theorem row131 : row data initData cuts 131 = true := by decide +kernel
theorem row132 : row data initData cuts 132 = true := by decide +kernel
theorem row133 : row data initData cuts 133 = true := by decide +kernel
theorem row134 : row data initData cuts 134 = true := by decide +kernel
theorem row135 : row data initData cuts 135 = true := by decide +kernel
theorem row136 : row data initData cuts 136 = true := by decide +kernel
end TreeAudit.Fixed144

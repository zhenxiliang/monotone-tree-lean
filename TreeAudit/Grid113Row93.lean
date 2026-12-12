import TreeAudit.Cuts113
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed113
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row93 : row data initData cuts 93 = true := by decide +kernel
theorem row94 : row data initData cuts 94 = true := by decide +kernel
theorem row95 : row data initData cuts 95 = true := by decide +kernel
theorem row96 : row data initData cuts 96 = true := by decide +kernel
theorem row97 : row data initData cuts 97 = true := by decide +kernel
theorem row98 : row data initData cuts 98 = true := by decide +kernel
theorem row99 : row data initData cuts 99 = true := by decide +kernel
theorem row100 : row data initData cuts 100 = true := by decide +kernel
end TreeAudit.Fixed113

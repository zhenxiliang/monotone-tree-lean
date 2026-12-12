import TreeAudit.Cuts140
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed140
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row133 : row data initData cuts 133 = true := by decide +kernel
theorem row134 : row data initData cuts 134 = true := by decide +kernel
theorem row135 : row data initData cuts 135 = true := by decide +kernel
theorem row136 : row data initData cuts 136 = true := by decide +kernel
end TreeAudit.Fixed140

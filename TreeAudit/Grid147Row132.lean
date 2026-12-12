import TreeAudit.Cuts147
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed147
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row132 : row data initData cuts 132 = true := by decide +kernel
theorem row133 : row data initData cuts 133 = true := by decide +kernel
theorem row134 : row data initData cuts 134 = true := by decide +kernel
theorem row135 : row data initData cuts 135 = true := by decide +kernel
theorem row136 : row data initData cuts 136 = true := by decide +kernel
theorem row137 : row data initData cuts 137 = true := by decide +kernel
end TreeAudit.Fixed147

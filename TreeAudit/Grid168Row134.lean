import TreeAudit.Cuts168
import TreeAudit.CommonDone
namespace TreeAudit.Fixed168
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row134 : row data initData cuts 134 = true := by decide +kernel
theorem row135 : row data initData cuts 135 = true := by decide +kernel
theorem row136 : row data initData cuts 136 = true := by decide +kernel
theorem row137 : row data initData cuts 137 = true := by decide +kernel
theorem row138 : row data initData cuts 138 = true := by decide +kernel
theorem row139 : row data initData cuts 139 = true := by decide +kernel
end TreeAudit.Fixed168

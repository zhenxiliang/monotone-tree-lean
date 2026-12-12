import TreeAudit.Cuts157
import TreeAudit.CommonDone
namespace TreeAudit.Fixed157
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row155 : row data initData cuts 155 = true := by decide +kernel
theorem row156 : row data initData cuts 156 = true := by decide +kernel
end TreeAudit.Fixed157

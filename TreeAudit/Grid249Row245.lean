import TreeAudit.Cuts249
import TreeAudit.CommonDone
namespace TreeAudit.Fixed249
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row245 : row data initData cuts 245 = true := by decide +kernel
theorem row246 : row data initData cuts 246 = true := by decide +kernel
end TreeAudit.Fixed249

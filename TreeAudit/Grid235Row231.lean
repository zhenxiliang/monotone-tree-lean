import TreeAudit.Cuts235
import TreeAudit.CommonDone
namespace TreeAudit.Fixed235
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row231 : row data initData cuts 231 = true := by decide +kernel
theorem row232 : row data initData cuts 232 = true := by decide +kernel
end TreeAudit.Fixed235

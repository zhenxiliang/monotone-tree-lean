import TreeAudit.Cuts249
import TreeAudit.CommonDone
namespace TreeAudit.Fixed249
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row247 : row data initData cuts 247 = true := by decide +kernel
theorem row248 : row data initData cuts 248 = true := by decide +kernel
end TreeAudit.Fixed249

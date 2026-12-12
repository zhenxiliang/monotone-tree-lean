import TreeAudit.Cuts228
import TreeAudit.CommonDone
namespace TreeAudit.Fixed228
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row225 : row data initData cuts 225 = true := by decide +kernel
theorem row226 : row data initData cuts 226 = true := by decide +kernel
end TreeAudit.Fixed228

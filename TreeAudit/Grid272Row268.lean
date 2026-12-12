import TreeAudit.Cuts272
import TreeAudit.CommonDone
namespace TreeAudit.Fixed272
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row268 : row data initData cuts 268 = true := by decide +kernel
theorem row269 : row data initData cuts 269 = true := by decide +kernel
end TreeAudit.Fixed272

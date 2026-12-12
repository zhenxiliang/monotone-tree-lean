import TreeAudit.Cuts272
import TreeAudit.CommonDone
namespace TreeAudit.Fixed272
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row270 : row data initData cuts 270 = true := by decide +kernel
theorem row271 : row data initData cuts 271 = true := by decide +kernel
end TreeAudit.Fixed272

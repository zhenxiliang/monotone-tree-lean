import TreeAudit.Cuts256
import TreeAudit.CommonDone
namespace TreeAudit.Fixed256
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row254 : row data initData cuts 254 = true := by decide +kernel
theorem row255 : row data initData cuts 255 = true := by decide +kernel
end TreeAudit.Fixed256

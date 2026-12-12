import TreeAudit.Cuts198
import TreeAudit.CommonDone
namespace TreeAudit.Fixed198
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row194 : row data initData cuts 194 = true := by decide +kernel
theorem row195 : row data initData cuts 195 = true := by decide +kernel
end TreeAudit.Fixed198

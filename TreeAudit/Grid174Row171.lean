import TreeAudit.Cuts174
import TreeAudit.CommonDone
namespace TreeAudit.Fixed174
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row171 : row data initData cuts 171 = true := by decide +kernel
end TreeAudit.Fixed174

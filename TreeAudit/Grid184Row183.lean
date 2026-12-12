import TreeAudit.Cuts184
import TreeAudit.CommonDone
namespace TreeAudit.Fixed184
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row183 : row data initData cuts 183 = true := by decide +kernel
end TreeAudit.Fixed184

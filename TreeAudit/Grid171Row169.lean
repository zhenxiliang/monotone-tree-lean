import TreeAudit.Cuts171
import TreeAudit.CommonDone
namespace TreeAudit.Fixed171
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row169 : row data initData cuts 169 = true := by decide +kernel
end TreeAudit.Fixed171

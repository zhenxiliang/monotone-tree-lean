import TreeAudit.Cuts188
import TreeAudit.CommonDone
namespace TreeAudit.Fixed188
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row186 : row data initData cuts 186 = true := by decide +kernel
theorem row187 : row data initData cuts 187 = true := by decide +kernel
end TreeAudit.Fixed188

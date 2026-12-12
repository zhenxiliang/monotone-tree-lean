import TreeAudit.Cuts188
import TreeAudit.CommonDone
namespace TreeAudit.Fixed188
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row183 : row data initData cuts 183 = true := by decide +kernel
theorem row184 : row data initData cuts 184 = true := by decide +kernel
theorem row185 : row data initData cuts 185 = true := by decide +kernel
end TreeAudit.Fixed188

import TreeAudit.Cuts232
import TreeAudit.CommonDone
namespace TreeAudit.Fixed232
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row228 : row data initData cuts 228 = true := by decide +kernel
theorem row229 : row data initData cuts 229 = true := by decide +kernel
end TreeAudit.Fixed232

import TreeAudit.Cuts232
import TreeAudit.CommonDone
namespace TreeAudit.Fixed232
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row230 : row data initData cuts 230 = true := by decide +kernel
theorem row231 : row data initData cuts 231 = true := by decide +kernel
end TreeAudit.Fixed232

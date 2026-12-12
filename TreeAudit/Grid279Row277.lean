import TreeAudit.Cuts279
import TreeAudit.CommonDone
namespace TreeAudit.Fixed279
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row277 : row data initData cuts 277 = true := by decide +kernel
theorem row278 : row data initData cuts 278 = true := by decide +kernel
end TreeAudit.Fixed279

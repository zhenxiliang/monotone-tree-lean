import TreeAudit.Cuts266
import TreeAudit.CommonDone
namespace TreeAudit.Fixed266
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row264 : row data initData cuts 264 = true := by decide +kernel
theorem row265 : row data initData cuts 265 = true := by decide +kernel
end TreeAudit.Fixed266

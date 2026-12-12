import TreeAudit.Cuts269
import TreeAudit.CommonDone
namespace TreeAudit.Fixed269
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row265 : row data initData cuts 265 = true := by decide +kernel
theorem row266 : row data initData cuts 266 = true := by decide +kernel
end TreeAudit.Fixed269

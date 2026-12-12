import TreeAudit.Cuts266
import TreeAudit.CommonDone
namespace TreeAudit.Fixed266
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row262 : row data initData cuts 262 = true := by decide +kernel
theorem row263 : row data initData cuts 263 = true := by decide +kernel
end TreeAudit.Fixed266

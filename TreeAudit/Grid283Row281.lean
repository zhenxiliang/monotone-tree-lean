import TreeAudit.Cuts283
import TreeAudit.CommonDone
namespace TreeAudit.Fixed283
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row281 : row data initData cuts 281 = true := by decide +kernel
theorem row282 : row data initData cuts 282 = true := by decide +kernel
end TreeAudit.Fixed283

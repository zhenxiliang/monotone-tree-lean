import TreeAudit.Cuts205
import TreeAudit.CommonDone
namespace TreeAudit.Fixed205
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row201 : row data initData cuts 201 = true := by decide +kernel
theorem row202 : row data initData cuts 202 = true := by decide +kernel
end TreeAudit.Fixed205

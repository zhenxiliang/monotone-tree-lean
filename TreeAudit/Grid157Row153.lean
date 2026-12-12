import TreeAudit.Cuts157
import TreeAudit.CommonDone
namespace TreeAudit.Fixed157
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row153 : row data initData cuts 153 = true := by decide +kernel
theorem row154 : row data initData cuts 154 = true := by decide +kernel
end TreeAudit.Fixed157

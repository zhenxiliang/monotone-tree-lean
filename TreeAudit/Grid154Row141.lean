import TreeAudit.Cuts154
import TreeAudit.CommonDone
namespace TreeAudit.Fixed154
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row141 : row data initData cuts 141 = true := by decide +kernel
theorem row142 : row data initData cuts 142 = true := by decide +kernel
theorem row143 : row data initData cuts 143 = true := by decide +kernel
theorem row144 : row data initData cuts 144 = true := by decide +kernel
end TreeAudit.Fixed154

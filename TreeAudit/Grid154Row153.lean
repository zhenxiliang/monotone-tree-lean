import TreeAudit.Cuts154
import TreeAudit.CommonDone
namespace TreeAudit.Fixed154
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row153 : row data initData cuts 153 = true := by decide +kernel
end TreeAudit.Fixed154

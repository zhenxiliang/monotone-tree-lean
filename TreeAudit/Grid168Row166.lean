import TreeAudit.Cuts168
import TreeAudit.CommonDone
namespace TreeAudit.Fixed168
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row166 : row data initData cuts 166 = true := by decide +kernel
end TreeAudit.Fixed168

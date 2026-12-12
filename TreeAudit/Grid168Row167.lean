import TreeAudit.Cuts168
import TreeAudit.CommonDone
namespace TreeAudit.Fixed168
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row167 : row data initData cuts 167 = true := by decide +kernel
end TreeAudit.Fixed168

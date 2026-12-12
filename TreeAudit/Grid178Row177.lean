import TreeAudit.Cuts178
import TreeAudit.CommonDone
namespace TreeAudit.Fixed178
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row177 : row data initData cuts 177 = true := by decide +kernel
end TreeAudit.Fixed178

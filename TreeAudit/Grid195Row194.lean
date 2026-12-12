import TreeAudit.Cuts195
import TreeAudit.CommonDone
namespace TreeAudit.Fixed195
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row194 : row data initData cuts 194 = true := by decide +kernel
end TreeAudit.Fixed195

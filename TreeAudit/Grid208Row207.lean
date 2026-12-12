import TreeAudit.Cuts208
import TreeAudit.CommonDone
namespace TreeAudit.Fixed208
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row207 : row data initData cuts 207 = true := by decide +kernel
end TreeAudit.Fixed208

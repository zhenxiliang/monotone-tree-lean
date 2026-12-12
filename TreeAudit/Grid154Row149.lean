import TreeAudit.Cuts154
import TreeAudit.CommonDone
namespace TreeAudit.Fixed154
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row149 : row data initData cuts 149 = true := by decide +kernel
theorem row150 : row data initData cuts 150 = true := by decide +kernel
end TreeAudit.Fixed154

import TreeAudit.Cuts191
import TreeAudit.CommonDone
namespace TreeAudit.Fixed191
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row190 : row data initData cuts 190 = true := by decide +kernel
end TreeAudit.Fixed191

import TreeAudit.Cuts279
import TreeAudit.CommonDone
namespace TreeAudit.Fixed279
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row275 : row data initData cuts 275 = true := by decide +kernel
theorem row276 : row data initData cuts 276 = true := by decide +kernel
end TreeAudit.Fixed279

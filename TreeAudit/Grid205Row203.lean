import TreeAudit.Cuts205
import TreeAudit.CommonDone
namespace TreeAudit.Fixed205
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row203 : row data initData cuts 203 = true := by decide +kernel
theorem row204 : row data initData cuts 204 = true := by decide +kernel
end TreeAudit.Fixed205

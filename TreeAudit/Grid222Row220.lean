import TreeAudit.Cuts222
import TreeAudit.CommonDone
namespace TreeAudit.Fixed222
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row220 : row data initData cuts 220 = true := by decide +kernel
theorem row221 : row data initData cuts 221 = true := by decide +kernel
end TreeAudit.Fixed222

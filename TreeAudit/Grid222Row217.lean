import TreeAudit.Cuts222
import TreeAudit.CommonDone
namespace TreeAudit.Fixed222
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row217 : row data initData cuts 217 = true := by decide +kernel
theorem row218 : row data initData cuts 218 = true := by decide +kernel
theorem row219 : row data initData cuts 219 = true := by decide +kernel
end TreeAudit.Fixed222

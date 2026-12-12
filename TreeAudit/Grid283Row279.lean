import TreeAudit.Cuts283
import TreeAudit.CommonDone
namespace TreeAudit.Fixed283
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row279 : row data initData cuts 279 = true := by decide +kernel
theorem row280 : row data initData cuts 280 = true := by decide +kernel
end TreeAudit.Fixed283

import TreeAudit.Cuts212
import TreeAudit.CommonDone
namespace TreeAudit.Fixed212
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row210 : row data initData cuts 210 = true := by decide +kernel
theorem row211 : row data initData cuts 211 = true := by decide +kernel
end TreeAudit.Fixed212

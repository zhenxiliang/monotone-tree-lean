import TreeAudit.Cuts212
import TreeAudit.CommonDone
namespace TreeAudit.Fixed212
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row207 : row data initData cuts 207 = true := by decide +kernel
theorem row208 : row data initData cuts 208 = true := by decide +kernel
theorem row209 : row data initData cuts 209 = true := by decide +kernel
end TreeAudit.Fixed212

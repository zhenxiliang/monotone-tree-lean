import TreeAudit.Cuts232
import TreeAudit.CommonDone
namespace TreeAudit.Fixed232
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row214 : row data initData cuts 214 = true := by decide +kernel
theorem row215 : row data initData cuts 215 = true := by decide +kernel
theorem row216 : row data initData cuts 216 = true := by decide +kernel
theorem row217 : row data initData cuts 217 = true := by decide +kernel
theorem row218 : row data initData cuts 218 = true := by decide +kernel
end TreeAudit.Fixed232

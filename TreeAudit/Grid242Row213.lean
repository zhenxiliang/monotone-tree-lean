import TreeAudit.Cuts242
import TreeAudit.CommonDone
namespace TreeAudit.Fixed242
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row213 : row data initData cuts 213 = true := by decide +kernel
theorem row214 : row data initData cuts 214 = true := by decide +kernel
theorem row215 : row data initData cuts 215 = true := by decide +kernel
theorem row216 : row data initData cuts 216 = true := by decide +kernel
theorem row217 : row data initData cuts 217 = true := by decide +kernel
end TreeAudit.Fixed242

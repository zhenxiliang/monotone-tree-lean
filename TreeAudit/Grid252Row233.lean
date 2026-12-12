import TreeAudit.Cuts252
import TreeAudit.CommonDone
namespace TreeAudit.Fixed252
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row233 : row data initData cuts 233 = true := by decide +kernel
theorem row234 : row data initData cuts 234 = true := by decide +kernel
theorem row235 : row data initData cuts 235 = true := by decide +kernel
theorem row236 : row data initData cuts 236 = true := by decide +kernel
theorem row237 : row data initData cuts 237 = true := by decide +kernel
end TreeAudit.Fixed252

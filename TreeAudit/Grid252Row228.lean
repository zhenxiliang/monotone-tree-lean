import TreeAudit.Cuts252
import TreeAudit.CommonDone
namespace TreeAudit.Fixed252
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row228 : row data initData cuts 228 = true := by decide +kernel
theorem row229 : row data initData cuts 229 = true := by decide +kernel
theorem row230 : row data initData cuts 230 = true := by decide +kernel
theorem row231 : row data initData cuts 231 = true := by decide +kernel
theorem row232 : row data initData cuts 232 = true := by decide +kernel
end TreeAudit.Fixed252

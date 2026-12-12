import TreeAudit.Cuts249
import TreeAudit.CommonDone
namespace TreeAudit.Fixed249
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row226 : row data initData cuts 226 = true := by decide +kernel
theorem row227 : row data initData cuts 227 = true := by decide +kernel
theorem row228 : row data initData cuts 228 = true := by decide +kernel
theorem row229 : row data initData cuts 229 = true := by decide +kernel
theorem row230 : row data initData cuts 230 = true := by decide +kernel
end TreeAudit.Fixed249

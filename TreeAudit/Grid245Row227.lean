import TreeAudit.Cuts245
import TreeAudit.CommonDone
namespace TreeAudit.Fixed245
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row227 : row data initData cuts 227 = true := by decide +kernel
theorem row228 : row data initData cuts 228 = true := by decide +kernel
theorem row229 : row data initData cuts 229 = true := by decide +kernel
theorem row230 : row data initData cuts 230 = true := by decide +kernel
theorem row231 : row data initData cuts 231 = true := by decide +kernel
end TreeAudit.Fixed245

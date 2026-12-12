import TreeAudit.Cuts259
import TreeAudit.CommonDone
namespace TreeAudit.Fixed259
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row225 : row data initData cuts 225 = true := by decide +kernel
theorem row226 : row data initData cuts 226 = true := by decide +kernel
theorem row227 : row data initData cuts 227 = true := by decide +kernel
theorem row228 : row data initData cuts 228 = true := by decide +kernel
theorem row229 : row data initData cuts 229 = true := by decide +kernel
end TreeAudit.Fixed259

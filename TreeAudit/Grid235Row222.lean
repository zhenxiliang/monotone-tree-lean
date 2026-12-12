import TreeAudit.Cuts235
import TreeAudit.CommonDone
namespace TreeAudit.Fixed235
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row222 : row data initData cuts 222 = true := by decide +kernel
theorem row223 : row data initData cuts 223 = true := by decide +kernel
theorem row224 : row data initData cuts 224 = true := by decide +kernel
theorem row225 : row data initData cuts 225 = true := by decide +kernel
theorem row226 : row data initData cuts 226 = true := by decide +kernel
end TreeAudit.Fixed235

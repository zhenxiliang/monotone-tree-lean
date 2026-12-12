import TreeAudit.Cuts272
import TreeAudit.CommonDone
namespace TreeAudit.Fixed272
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row258 : row data initData cuts 258 = true := by decide +kernel
theorem row259 : row data initData cuts 259 = true := by decide +kernel
theorem row260 : row data initData cuts 260 = true := by decide +kernel
theorem row261 : row data initData cuts 261 = true := by decide +kernel
theorem row262 : row data initData cuts 262 = true := by decide +kernel
end TreeAudit.Fixed272

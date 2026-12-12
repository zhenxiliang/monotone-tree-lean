import TreeAudit.Cuts269
import TreeAudit.CommonDone
namespace TreeAudit.Fixed269
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row255 : row data initData cuts 255 = true := by decide +kernel
theorem row256 : row data initData cuts 256 = true := by decide +kernel
theorem row257 : row data initData cuts 257 = true := by decide +kernel
theorem row258 : row data initData cuts 258 = true := by decide +kernel
theorem row259 : row data initData cuts 259 = true := by decide +kernel
end TreeAudit.Fixed269

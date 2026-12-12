import TreeAudit.Cuts283
import TreeAudit.CommonDone
namespace TreeAudit.Fixed283
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row254 : row data initData cuts 254 = true := by decide +kernel
theorem row255 : row data initData cuts 255 = true := by decide +kernel
theorem row256 : row data initData cuts 256 = true := by decide +kernel
theorem row257 : row data initData cuts 257 = true := by decide +kernel
theorem row258 : row data initData cuts 258 = true := by decide +kernel
end TreeAudit.Fixed283

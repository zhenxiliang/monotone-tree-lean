import TreeAudit.Cuts269
import TreeAudit.CommonDone
namespace TreeAudit.Fixed269
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row240 : row data initData cuts 240 = true := by decide +kernel
theorem row241 : row data initData cuts 241 = true := by decide +kernel
theorem row242 : row data initData cuts 242 = true := by decide +kernel
theorem row243 : row data initData cuts 243 = true := by decide +kernel
theorem row244 : row data initData cuts 244 = true := by decide +kernel
end TreeAudit.Fixed269

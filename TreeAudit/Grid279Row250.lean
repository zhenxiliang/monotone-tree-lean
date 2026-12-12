import TreeAudit.Cuts279
import TreeAudit.CommonDone
namespace TreeAudit.Fixed279
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row250 : row data initData cuts 250 = true := by decide +kernel
theorem row251 : row data initData cuts 251 = true := by decide +kernel
theorem row252 : row data initData cuts 252 = true := by decide +kernel
theorem row253 : row data initData cuts 253 = true := by decide +kernel
theorem row254 : row data initData cuts 254 = true := by decide +kernel
end TreeAudit.Fixed279

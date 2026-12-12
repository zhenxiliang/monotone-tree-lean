import TreeAudit.Cuts286
import TreeAudit.CommonDone
namespace TreeAudit.Fixed286
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row261 : row data initData cuts 261 = true := by decide +kernel
theorem row262 : row data initData cuts 262 = true := by decide +kernel
theorem row263 : row data initData cuts 263 = true := by decide +kernel
theorem row264 : row data initData cuts 264 = true := by decide +kernel
theorem row265 : row data initData cuts 265 = true := by decide +kernel
end TreeAudit.Fixed286

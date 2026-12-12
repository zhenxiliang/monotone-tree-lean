import TreeAudit.Cuts184
import TreeAudit.CommonDone
namespace TreeAudit.Fixed184
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row178 : row data initData cuts 178 = true := by decide +kernel
theorem row179 : row data initData cuts 179 = true := by decide +kernel
theorem row180 : row data initData cuts 180 = true := by decide +kernel
end TreeAudit.Fixed184

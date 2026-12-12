import TreeAudit.Cuts164
import TreeAudit.CommonDone
namespace TreeAudit.Fixed164
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row143 : row data initData cuts 143 = true := by decide +kernel
theorem row144 : row data initData cuts 144 = true := by decide +kernel
theorem row145 : row data initData cuts 145 = true := by decide +kernel
theorem row146 : row data initData cuts 146 = true := by decide +kernel
theorem row147 : row data initData cuts 147 = true := by decide +kernel
theorem row148 : row data initData cuts 148 = true := by decide +kernel
end TreeAudit.Fixed164

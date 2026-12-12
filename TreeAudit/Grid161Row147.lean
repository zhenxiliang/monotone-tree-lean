import TreeAudit.Cuts161
import TreeAudit.CommonDone
namespace TreeAudit.Fixed161
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row147 : row data initData cuts 147 = true := by decide +kernel
theorem row148 : row data initData cuts 148 = true := by decide +kernel
theorem row149 : row data initData cuts 149 = true := by decide +kernel
theorem row150 : row data initData cuts 150 = true := by decide +kernel
theorem row151 : row data initData cuts 151 = true := by decide +kernel
end TreeAudit.Fixed161

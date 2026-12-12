import TreeAudit.Cuts184
import TreeAudit.CommonDone
namespace TreeAudit.Fixed184
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row160 : row data initData cuts 160 = true := by decide +kernel
theorem row161 : row data initData cuts 161 = true := by decide +kernel
theorem row162 : row data initData cuts 162 = true := by decide +kernel
theorem row163 : row data initData cuts 163 = true := by decide +kernel
theorem row164 : row data initData cuts 164 = true := by decide +kernel
theorem row165 : row data initData cuts 165 = true := by decide +kernel
end TreeAudit.Fixed184

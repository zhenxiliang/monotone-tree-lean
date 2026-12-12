import TreeAudit.Cuts195
import TreeAudit.CommonDone
namespace TreeAudit.Fixed195
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row161 : row data initData cuts 161 = true := by decide +kernel
theorem row162 : row data initData cuts 162 = true := by decide +kernel
theorem row163 : row data initData cuts 163 = true := by decide +kernel
theorem row164 : row data initData cuts 164 = true := by decide +kernel
theorem row165 : row data initData cuts 165 = true := by decide +kernel
theorem row166 : row data initData cuts 166 = true := by decide +kernel
end TreeAudit.Fixed195

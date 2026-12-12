import TreeAudit.Cuts171
import TreeAudit.CommonDone
namespace TreeAudit.Fixed171
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row165 : row data initData cuts 165 = true := by decide +kernel
theorem row166 : row data initData cuts 166 = true := by decide +kernel
theorem row167 : row data initData cuts 167 = true := by decide +kernel
end TreeAudit.Fixed171

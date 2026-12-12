import TreeAudit.Cuts174
import TreeAudit.CommonDone
namespace TreeAudit.Fixed174
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row163 : row data initData cuts 163 = true := by decide +kernel
theorem row164 : row data initData cuts 164 = true := by decide +kernel
theorem row165 : row data initData cuts 165 = true := by decide +kernel
theorem row166 : row data initData cuts 166 = true := by decide +kernel
theorem row167 : row data initData cuts 167 = true := by decide +kernel
end TreeAudit.Fixed174

import TreeAudit.Cuts218
import TreeAudit.CommonDone
namespace TreeAudit.Fixed218
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row192 : row data initData cuts 192 = true := by decide +kernel
theorem row193 : row data initData cuts 193 = true := by decide +kernel
theorem row194 : row data initData cuts 194 = true := by decide +kernel
theorem row195 : row data initData cuts 195 = true := by decide +kernel
theorem row196 : row data initData cuts 196 = true := by decide +kernel
theorem row197 : row data initData cuts 197 = true := by decide +kernel
end TreeAudit.Fixed218

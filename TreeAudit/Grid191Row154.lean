import TreeAudit.Cuts191
import TreeAudit.CommonDone
namespace TreeAudit.Fixed191
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row154 : row data initData cuts 154 = true := by decide +kernel
theorem row155 : row data initData cuts 155 = true := by decide +kernel
theorem row156 : row data initData cuts 156 = true := by decide +kernel
theorem row157 : row data initData cuts 157 = true := by decide +kernel
theorem row158 : row data initData cuts 158 = true := by decide +kernel
theorem row159 : row data initData cuts 159 = true := by decide +kernel
end TreeAudit.Fixed191

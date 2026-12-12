import TreeAudit.Cuts215
import TreeAudit.CommonDone
namespace TreeAudit.Fixed215
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row182 : row data initData cuts 182 = true := by decide +kernel
theorem row183 : row data initData cuts 183 = true := by decide +kernel
theorem row184 : row data initData cuts 184 = true := by decide +kernel
theorem row185 : row data initData cuts 185 = true := by decide +kernel
theorem row186 : row data initData cuts 186 = true := by decide +kernel
theorem row187 : row data initData cuts 187 = true := by decide +kernel
end TreeAudit.Fixed215

import TreeAudit.Cuts205
import TreeAudit.CommonDone
namespace TreeAudit.Fixed205
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row185 : row data initData cuts 185 = true := by decide +kernel
theorem row186 : row data initData cuts 186 = true := by decide +kernel
theorem row187 : row data initData cuts 187 = true := by decide +kernel
theorem row188 : row data initData cuts 188 = true := by decide +kernel
theorem row189 : row data initData cuts 189 = true := by decide +kernel
theorem row190 : row data initData cuts 190 = true := by decide +kernel
end TreeAudit.Fixed205

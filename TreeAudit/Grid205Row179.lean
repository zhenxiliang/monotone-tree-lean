import TreeAudit.Cuts205
import TreeAudit.CommonDone
namespace TreeAudit.Fixed205
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row179 : row data initData cuts 179 = true := by decide +kernel
theorem row180 : row data initData cuts 180 = true := by decide +kernel
theorem row181 : row data initData cuts 181 = true := by decide +kernel
theorem row182 : row data initData cuts 182 = true := by decide +kernel
theorem row183 : row data initData cuts 183 = true := by decide +kernel
theorem row184 : row data initData cuts 184 = true := by decide +kernel
end TreeAudit.Fixed205

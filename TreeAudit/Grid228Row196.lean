import TreeAudit.Cuts228
import TreeAudit.CommonDone
namespace TreeAudit.Fixed228
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row196 : row data initData cuts 196 = true := by decide +kernel
theorem row197 : row data initData cuts 197 = true := by decide +kernel
theorem row198 : row data initData cuts 198 = true := by decide +kernel
theorem row199 : row data initData cuts 199 = true := by decide +kernel
theorem row200 : row data initData cuts 200 = true := by decide +kernel
end TreeAudit.Fixed228

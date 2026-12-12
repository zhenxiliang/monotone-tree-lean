import TreeAudit.Cuts201
import TreeAudit.CommonDone
namespace TreeAudit.Fixed201
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row198 : row data initData cuts 198 = true := by decide +kernel
theorem row199 : row data initData cuts 199 = true := by decide +kernel
theorem row200 : row data initData cuts 200 = true := by decide +kernel
end TreeAudit.Fixed201

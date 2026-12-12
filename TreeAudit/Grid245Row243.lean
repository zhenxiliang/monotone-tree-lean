import TreeAudit.Cuts245
import TreeAudit.CommonDone
namespace TreeAudit.Fixed245
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row243 : row data initData cuts 243 = true := by decide +kernel
theorem row244 : row data initData cuts 244 = true := by decide +kernel
end TreeAudit.Fixed245

import TreeAudit.Cuts245
import TreeAudit.CommonDone
namespace TreeAudit.Fixed245
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row241 : row data initData cuts 241 = true := by decide +kernel
theorem row242 : row data initData cuts 242 = true := by decide +kernel
end TreeAudit.Fixed245

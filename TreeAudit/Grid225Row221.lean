import TreeAudit.Cuts225
import TreeAudit.CommonDone
namespace TreeAudit.Fixed225
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row221 : row data initData cuts 221 = true := by decide +kernel
theorem row222 : row data initData cuts 222 = true := by decide +kernel
end TreeAudit.Fixed225

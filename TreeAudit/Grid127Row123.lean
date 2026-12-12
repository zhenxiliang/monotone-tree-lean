import TreeAudit.Cuts127
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed127
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row123 : row data initData cuts 123 = true := by decide +kernel
theorem row124 : row data initData cuts 124 = true := by decide +kernel
end TreeAudit.Fixed127

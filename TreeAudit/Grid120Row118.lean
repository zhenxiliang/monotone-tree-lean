import TreeAudit.Cuts120
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed120
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row118 : row data initData cuts 118 = true := by decide +kernel
theorem row119 : row data initData cuts 119 = true := by decide +kernel
end TreeAudit.Fixed120

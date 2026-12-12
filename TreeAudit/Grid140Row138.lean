import TreeAudit.Cuts140
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed140
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row138 : row data initData cuts 138 = true := by decide +kernel
theorem row139 : row data initData cuts 139 = true := by decide +kernel
end TreeAudit.Fixed140

import TreeAudit.Cuts110
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed110
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row106 : row data initData cuts 106 = true := by decide +kernel
theorem row107 : row data initData cuts 107 = true := by decide +kernel
end TreeAudit.Fixed110

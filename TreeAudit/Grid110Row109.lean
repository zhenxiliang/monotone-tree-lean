import TreeAudit.Cuts110
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed110
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row109 : row data initData cuts 109 = true := by decide +kernel
end TreeAudit.Fixed110

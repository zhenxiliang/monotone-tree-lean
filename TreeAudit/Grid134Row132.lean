import TreeAudit.Cuts134
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed134
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row132 : row data initData cuts 132 = true := by decide +kernel
end TreeAudit.Fixed134

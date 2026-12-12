import TreeAudit.Cuts103
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed103
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row100 : row data initData cuts 100 = true := by decide +kernel
end TreeAudit.Fixed103

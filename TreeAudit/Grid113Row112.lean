import TreeAudit.Cuts113
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed113
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row112 : row data initData cuts 112 = true := by decide +kernel
end TreeAudit.Fixed113

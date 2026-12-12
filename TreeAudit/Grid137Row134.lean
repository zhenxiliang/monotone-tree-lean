import TreeAudit.Cuts137
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed137
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row134 : row data initData cuts 134 = true := by decide +kernel
end TreeAudit.Fixed137

import TreeAudit.Cuts151
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed151
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row150 : row data initData cuts 150 = true := by decide +kernel
end TreeAudit.Fixed151

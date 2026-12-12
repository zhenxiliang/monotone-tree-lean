import TreeAudit.Cuts151
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed151
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row148 : row data initData cuts 148 = true := by decide +kernel
theorem row149 : row data initData cuts 149 = true := by decide +kernel
end TreeAudit.Fixed151

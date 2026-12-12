import TreeAudit.Cuts151
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed151
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row142 : row data initData cuts 142 = true := by decide +kernel
theorem row143 : row data initData cuts 143 = true := by decide +kernel
theorem row144 : row data initData cuts 144 = true := by decide +kernel
theorem row145 : row data initData cuts 145 = true := by decide +kernel
theorem row146 : row data initData cuts 146 = true := by decide +kernel
theorem row147 : row data initData cuts 147 = true := by decide +kernel
end TreeAudit.Fixed151

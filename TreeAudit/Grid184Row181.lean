import TreeAudit.Cuts184
import TreeAudit.CommonDone
namespace TreeAudit.Fixed184
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row181 : row data initData cuts 181 = true := by decide +kernel
theorem row182 : row data initData cuts 182 = true := by decide +kernel
end TreeAudit.Fixed184

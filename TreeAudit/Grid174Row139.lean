import TreeAudit.Cuts174
import TreeAudit.CommonDone
namespace TreeAudit.Fixed174
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row139 : row data initData cuts 139 = true := by decide +kernel
theorem row140 : row data initData cuts 140 = true := by decide +kernel
theorem row141 : row data initData cuts 141 = true := by decide +kernel
theorem row142 : row data initData cuts 142 = true := by decide +kernel
theorem row143 : row data initData cuts 143 = true := by decide +kernel
theorem row144 : row data initData cuts 144 = true := by decide +kernel
end TreeAudit.Fixed174

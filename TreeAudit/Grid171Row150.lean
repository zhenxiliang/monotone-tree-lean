import TreeAudit.Cuts171
import TreeAudit.CommonDone
namespace TreeAudit.Fixed171
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row150 : row data initData cuts 150 = true := by decide +kernel
theorem row151 : row data initData cuts 151 = true := by decide +kernel
theorem row152 : row data initData cuts 152 = true := by decide +kernel
theorem row153 : row data initData cuts 153 = true := by decide +kernel
theorem row154 : row data initData cuts 154 = true := by decide +kernel
theorem row155 : row data initData cuts 155 = true := by decide +kernel
end TreeAudit.Fixed171

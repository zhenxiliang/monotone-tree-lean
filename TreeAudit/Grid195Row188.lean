import TreeAudit.Cuts195
import TreeAudit.CommonDone
namespace TreeAudit.Fixed195
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row188 : row data initData cuts 188 = true := by decide +kernel
theorem row189 : row data initData cuts 189 = true := by decide +kernel
theorem row190 : row data initData cuts 190 = true := by decide +kernel
end TreeAudit.Fixed195

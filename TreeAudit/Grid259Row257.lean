import TreeAudit.Cuts259
import TreeAudit.CommonDone
namespace TreeAudit.Fixed259
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row257 : row data initData cuts 257 = true := by decide +kernel
theorem row258 : row data initData cuts 258 = true := by decide +kernel
end TreeAudit.Fixed259

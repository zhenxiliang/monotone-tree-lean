import TreeAudit.Cuts259
import TreeAudit.CommonDone
namespace TreeAudit.Fixed259
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row255 : row data initData cuts 255 = true := by decide +kernel
theorem row256 : row data initData cuts 256 = true := by decide +kernel
end TreeAudit.Fixed259

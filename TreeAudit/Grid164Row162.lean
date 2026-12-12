import TreeAudit.Cuts164
import TreeAudit.CommonDone
namespace TreeAudit.Fixed164
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row162 : row data initData cuts 162 = true := by decide +kernel
theorem row163 : row data initData cuts 163 = true := by decide +kernel
end TreeAudit.Fixed164

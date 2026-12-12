import TreeAudit.Cuts164
import TreeAudit.CommonDone
namespace TreeAudit.Fixed164
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row160 : row data initData cuts 160 = true := by decide +kernel
theorem row161 : row data initData cuts 161 = true := by decide +kernel
end TreeAudit.Fixed164

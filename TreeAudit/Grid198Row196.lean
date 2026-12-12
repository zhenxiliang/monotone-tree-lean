import TreeAudit.Cuts198
import TreeAudit.CommonDone
namespace TreeAudit.Fixed198
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row196 : row data initData cuts 196 = true := by decide +kernel
theorem row197 : row data initData cuts 197 = true := by decide +kernel
end TreeAudit.Fixed198

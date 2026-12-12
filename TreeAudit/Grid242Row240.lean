import TreeAudit.Cuts242
import TreeAudit.CommonDone
namespace TreeAudit.Fixed242
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row240 : row data initData cuts 240 = true := by decide +kernel
theorem row241 : row data initData cuts 241 = true := by decide +kernel
end TreeAudit.Fixed242

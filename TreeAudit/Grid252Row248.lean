import TreeAudit.Cuts252
import TreeAudit.CommonDone
namespace TreeAudit.Fixed252
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row248 : row data initData cuts 248 = true := by decide +kernel
theorem row249 : row data initData cuts 249 = true := by decide +kernel
end TreeAudit.Fixed252

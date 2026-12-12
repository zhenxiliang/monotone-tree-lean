import TreeAudit.Cuts252
import TreeAudit.CommonDone
namespace TreeAudit.Fixed252
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row250 : row data initData cuts 250 = true := by decide +kernel
theorem row251 : row data initData cuts 251 = true := by decide +kernel
end TreeAudit.Fixed252

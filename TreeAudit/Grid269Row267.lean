import TreeAudit.Cuts269
import TreeAudit.CommonDone
namespace TreeAudit.Fixed269
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row267 : row data initData cuts 267 = true := by decide +kernel
theorem row268 : row data initData cuts 268 = true := by decide +kernel
end TreeAudit.Fixed269

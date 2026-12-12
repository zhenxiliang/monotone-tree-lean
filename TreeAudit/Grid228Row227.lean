import TreeAudit.Cuts228
import TreeAudit.CommonDone
namespace TreeAudit.Fixed228
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row227 : row data initData cuts 227 = true := by decide +kernel
end TreeAudit.Fixed228

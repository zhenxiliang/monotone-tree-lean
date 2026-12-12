import TreeAudit.Cuts154
import TreeAudit.CommonDone
namespace TreeAudit.Fixed154
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col152_14 : column data initData cuts 152 14 = true := by decide +kernel
end TreeAudit.Fixed154

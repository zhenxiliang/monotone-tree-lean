import TreeAudit.Cuts83
import TreeAudit.GridParts
namespace TreeAudit.Fixed83
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col81_9 : column data initData cuts 81 9 = true := by decide +kernel
end TreeAudit.Fixed83

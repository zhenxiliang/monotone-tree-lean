import TreeAudit.Cuts97
import TreeAudit.GridParts
namespace TreeAudit.Fixed97
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col95_8 : column data initData cuts 95 8 = true := by decide +kernel
theorem col95_9 : column data initData cuts 95 9 = true := by decide +kernel
theorem col95_10 : column data initData cuts 95 10 = true := by decide +kernel
end TreeAudit.Fixed97

import TreeAudit.Cuts97
import TreeAudit.GridParts
namespace TreeAudit.Fixed97
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col95_20 : column data initData cuts 95 20 = true := by decide +kernel
theorem col95_21 : column data initData cuts 95 21 = true := by decide +kernel
theorem col95_22 : column data initData cuts 95 22 = true := by decide +kernel
end TreeAudit.Fixed97

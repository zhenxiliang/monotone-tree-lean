import TreeAudit.Cuts97
import TreeAudit.GridParts
namespace TreeAudit.Fixed97
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col95_11 : column data initData cuts 95 11 = true := by decide +kernel
theorem col95_12 : column data initData cuts 95 12 = true := by decide +kernel
theorem col95_13 : column data initData cuts 95 13 = true := by decide +kernel
theorem col95_14 : column data initData cuts 95 14 = true := by decide +kernel
end TreeAudit.Fixed97

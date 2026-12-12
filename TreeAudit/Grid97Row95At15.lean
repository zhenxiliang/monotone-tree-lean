import TreeAudit.Cuts97
import TreeAudit.GridParts
namespace TreeAudit.Fixed97
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col95_15 : column data initData cuts 95 15 = true := by decide +kernel
theorem col95_16 : column data initData cuts 95 16 = true := by decide +kernel
theorem col95_17 : column data initData cuts 95 17 = true := by decide +kernel
theorem col95_18 : column data initData cuts 95 18 = true := by decide +kernel
theorem col95_19 : column data initData cuts 95 19 = true := by decide +kernel
end TreeAudit.Fixed97

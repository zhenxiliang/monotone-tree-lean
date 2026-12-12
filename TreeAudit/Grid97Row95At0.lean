import TreeAudit.Cuts97
import TreeAudit.GridParts
namespace TreeAudit.Fixed97
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col95_0 : column data initData cuts 95 0 = true := by decide +kernel
theorem col95_1 : column data initData cuts 95 1 = true := by decide +kernel
theorem col95_2 : column data initData cuts 95 2 = true := by decide +kernel
theorem col95_3 : column data initData cuts 95 3 = true := by decide +kernel
theorem col95_4 : column data initData cuts 95 4 = true := by decide +kernel
theorem col95_5 : column data initData cuts 95 5 = true := by decide +kernel
theorem col95_6 : column data initData cuts 95 6 = true := by decide +kernel
theorem col95_7 : column data initData cuts 95 7 = true := by decide +kernel
end TreeAudit.Fixed97

import TreeAudit.Cuts87
import TreeAudit.GridParts
namespace TreeAudit.Fixed87
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col85_0 : column data initData cuts 85 0 = true := by decide +kernel
theorem col85_1 : column data initData cuts 85 1 = true := by decide +kernel
theorem col85_2 : column data initData cuts 85 2 = true := by decide +kernel
theorem col85_3 : column data initData cuts 85 3 = true := by decide +kernel
theorem col85_4 : column data initData cuts 85 4 = true := by decide +kernel
theorem col85_5 : column data initData cuts 85 5 = true := by decide +kernel
theorem col85_6 : column data initData cuts 85 6 = true := by decide +kernel
theorem col85_7 : column data initData cuts 85 7 = true := by decide +kernel
theorem col85_8 : column data initData cuts 85 8 = true := by decide +kernel
end TreeAudit.Fixed87

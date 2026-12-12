import TreeAudit.Cuts83
import TreeAudit.GridParts
namespace TreeAudit.Fixed83
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col81_0 : column data initData cuts 81 0 = true := by decide +kernel
theorem col81_1 : column data initData cuts 81 1 = true := by decide +kernel
theorem col81_2 : column data initData cuts 81 2 = true := by decide +kernel
theorem col81_3 : column data initData cuts 81 3 = true := by decide +kernel
theorem col81_4 : column data initData cuts 81 4 = true := by decide +kernel
theorem col81_5 : column data initData cuts 81 5 = true := by decide +kernel
theorem col81_6 : column data initData cuts 81 6 = true := by decide +kernel
theorem col81_7 : column data initData cuts 81 7 = true := by decide +kernel
theorem col81_8 : column data initData cuts 81 8 = true := by decide +kernel
end TreeAudit.Fixed83

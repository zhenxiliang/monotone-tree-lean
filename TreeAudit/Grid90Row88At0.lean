import TreeAudit.Cuts90
import TreeAudit.GridParts
namespace TreeAudit.Fixed90
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col88_0 : column data initData cuts 88 0 = true := by decide +kernel
theorem col88_1 : column data initData cuts 88 1 = true := by decide +kernel
theorem col88_2 : column data initData cuts 88 2 = true := by decide +kernel
theorem col88_3 : column data initData cuts 88 3 = true := by decide +kernel
theorem col88_4 : column data initData cuts 88 4 = true := by decide +kernel
theorem col88_5 : column data initData cuts 88 5 = true := by decide +kernel
theorem col88_6 : column data initData cuts 88 6 = true := by decide +kernel
theorem col88_7 : column data initData cuts 88 7 = true := by decide +kernel
end TreeAudit.Fixed90

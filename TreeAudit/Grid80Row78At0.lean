import TreeAudit.Cuts80
import TreeAudit.GridParts
namespace TreeAudit.Fixed80
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col78_0 : column data initData cuts 78 0 = true := by decide +kernel
theorem col78_1 : column data initData cuts 78 1 = true := by decide +kernel
theorem col78_2 : column data initData cuts 78 2 = true := by decide +kernel
theorem col78_3 : column data initData cuts 78 3 = true := by decide +kernel
theorem col78_4 : column data initData cuts 78 4 = true := by decide +kernel
theorem col78_5 : column data initData cuts 78 5 = true := by decide +kernel
theorem col78_6 : column data initData cuts 78 6 = true := by decide +kernel
end TreeAudit.Fixed80

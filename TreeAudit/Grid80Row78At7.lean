import TreeAudit.Cuts80
import TreeAudit.GridParts
namespace TreeAudit.Fixed80
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col78_7 : column data initData cuts 78 7 = true := by decide +kernel
theorem col78_8 : column data initData cuts 78 8 = true := by decide +kernel
theorem col78_9 : column data initData cuts 78 9 = true := by decide +kernel
theorem col78_10 : column data initData cuts 78 10 = true := by decide +kernel
theorem col78_11 : column data initData cuts 78 11 = true := by decide +kernel
end TreeAudit.Fixed80

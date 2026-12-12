import TreeAudit.Cuts80
import TreeAudit.GridParts
namespace TreeAudit.Fixed80
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col78_12 : column data initData cuts 78 12 = true := by decide +kernel
theorem col78_13 : column data initData cuts 78 13 = true := by decide +kernel
theorem col78_14 : column data initData cuts 78 14 = true := by decide +kernel
end TreeAudit.Fixed80

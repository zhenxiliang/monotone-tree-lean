import TreeAudit.Cuts90
import TreeAudit.GridParts
namespace TreeAudit.Fixed90
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col88_11 : column data initData cuts 88 11 = true := by decide +kernel
theorem col88_12 : column data initData cuts 88 12 = true := by decide +kernel
theorem col88_13 : column data initData cuts 88 13 = true := by decide +kernel
theorem col88_14 : column data initData cuts 88 14 = true := by decide +kernel
end TreeAudit.Fixed90

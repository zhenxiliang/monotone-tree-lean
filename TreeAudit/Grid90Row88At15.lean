import TreeAudit.Cuts90
import TreeAudit.GridParts
namespace TreeAudit.Fixed90
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col88_15 : column data initData cuts 88 15 = true := by decide +kernel
theorem col88_16 : column data initData cuts 88 16 = true := by decide +kernel
theorem col88_17 : column data initData cuts 88 17 = true := by decide +kernel
theorem col88_18 : column data initData cuts 88 18 = true := by decide +kernel
theorem col88_19 : column data initData cuts 88 19 = true := by decide +kernel
end TreeAudit.Fixed90

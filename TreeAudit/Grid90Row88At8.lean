import TreeAudit.Cuts90
import TreeAudit.GridParts
namespace TreeAudit.Fixed90
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col88_8 : column data initData cuts 88 8 = true := by decide +kernel
theorem col88_9 : column data initData cuts 88 9 = true := by decide +kernel
theorem col88_10 : column data initData cuts 88 10 = true := by decide +kernel
end TreeAudit.Fixed90

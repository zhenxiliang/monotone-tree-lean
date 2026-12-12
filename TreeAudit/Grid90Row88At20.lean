import TreeAudit.Cuts90
import TreeAudit.GridParts
namespace TreeAudit.Fixed90
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col88_20 : column data initData cuts 88 20 = true := by decide +kernel
theorem col88_21 : column data initData cuts 88 21 = true := by decide +kernel
end TreeAudit.Fixed90

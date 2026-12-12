import TreeAudit.Cuts107
import TreeAudit.GridParts
namespace TreeAudit.Fixed107
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col105_15 : column data initData cuts 105 15 = true := by decide +kernel
theorem col105_16 : column data initData cuts 105 16 = true := by decide +kernel
theorem col105_17 : column data initData cuts 105 17 = true := by decide +kernel
theorem col105_18 : column data initData cuts 105 18 = true := by decide +kernel
theorem col105_19 : column data initData cuts 105 19 = true := by decide +kernel
end TreeAudit.Fixed107

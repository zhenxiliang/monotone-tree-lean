import TreeAudit.Cuts93
import TreeAudit.GridParts
namespace TreeAudit.Fixed93
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col91_12 : column data initData cuts 91 12 = true := by decide +kernel
theorem col91_13 : column data initData cuts 91 13 = true := by decide +kernel
theorem col91_14 : column data initData cuts 91 14 = true := by decide +kernel
theorem col91_15 : column data initData cuts 91 15 = true := by decide +kernel
theorem col91_16 : column data initData cuts 91 16 = true := by decide +kernel
theorem col91_17 : column data initData cuts 91 17 = true := by decide +kernel
end TreeAudit.Fixed93

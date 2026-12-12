import TreeAudit.Cuts76
import TreeAudit.GridParts
namespace TreeAudit.Fixed76
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col74_7 : column data initData cuts 74 7 = true := by decide +kernel
theorem col74_8 : column data initData cuts 74 8 = true := by decide +kernel
theorem col74_9 : column data initData cuts 74 9 = true := by decide +kernel
theorem col74_10 : column data initData cuts 74 10 = true := by decide +kernel
theorem col74_11 : column data initData cuts 74 11 = true := by decide +kernel
theorem col74_12 : column data initData cuts 74 12 = true := by decide +kernel
end TreeAudit.Fixed76

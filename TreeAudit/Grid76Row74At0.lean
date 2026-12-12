import TreeAudit.Cuts76
import TreeAudit.GridParts
namespace TreeAudit.Fixed76
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col74_0 : column data initData cuts 74 0 = true := by decide +kernel
theorem col74_1 : column data initData cuts 74 1 = true := by decide +kernel
theorem col74_2 : column data initData cuts 74 2 = true := by decide +kernel
theorem col74_3 : column data initData cuts 74 3 = true := by decide +kernel
theorem col74_4 : column data initData cuts 74 4 = true := by decide +kernel
theorem col74_5 : column data initData cuts 74 5 = true := by decide +kernel
theorem col74_6 : column data initData cuts 74 6 = true := by decide +kernel
end TreeAudit.Fixed76

import TreeAudit.Cuts66
import TreeAudit.GridParts
namespace TreeAudit.Fixed66
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col64_0 : column data initData cuts 64 0 = true := by decide +kernel
theorem col64_1 : column data initData cuts 64 1 = true := by decide +kernel
theorem col64_2 : column data initData cuts 64 2 = true := by decide +kernel
theorem col64_3 : column data initData cuts 64 3 = true := by decide +kernel
theorem col64_4 : column data initData cuts 64 4 = true := by decide +kernel
theorem col64_5 : column data initData cuts 64 5 = true := by decide +kernel
end TreeAudit.Fixed66

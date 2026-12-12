import TreeAudit.Cuts117
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed117
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col115_11 : column data initData cuts 115 11 = true := by decide +kernel
theorem col115_12 : column data initData cuts 115 12 = true := by decide +kernel
theorem col115_13 : column data initData cuts 115 13 = true := by decide +kernel
theorem col115_14 : column data initData cuts 115 14 = true := by decide +kernel
theorem col115_15 : column data initData cuts 115 15 = true := by decide +kernel
theorem col115_16 : column data initData cuts 115 16 = true := by decide +kernel
theorem col115_17 : column data initData cuts 115 17 = true := by decide +kernel
end TreeAudit.Fixed117

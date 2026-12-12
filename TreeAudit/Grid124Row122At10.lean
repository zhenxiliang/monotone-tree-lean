import TreeAudit.Cuts124
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed124
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col122_10 : column data initData cuts 122 10 = true := by decide +kernel
theorem col122_11 : column data initData cuts 122 11 = true := by decide +kernel
theorem col122_12 : column data initData cuts 122 12 = true := by decide +kernel
theorem col122_13 : column data initData cuts 122 13 = true := by decide +kernel
theorem col122_14 : column data initData cuts 122 14 = true := by decide +kernel
theorem col122_15 : column data initData cuts 122 15 = true := by decide +kernel
theorem col122_16 : column data initData cuts 122 16 = true := by decide +kernel
end TreeAudit.Fixed124

import TreeAudit.Cuts124
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed124
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col122_0 : column data initData cuts 122 0 = true := by decide +kernel
theorem col122_1 : column data initData cuts 122 1 = true := by decide +kernel
theorem col122_2 : column data initData cuts 122 2 = true := by decide +kernel
theorem col122_3 : column data initData cuts 122 3 = true := by decide +kernel
theorem col122_4 : column data initData cuts 122 4 = true := by decide +kernel
theorem col122_5 : column data initData cuts 122 5 = true := by decide +kernel
theorem col122_6 : column data initData cuts 122 6 = true := by decide +kernel
theorem col122_7 : column data initData cuts 122 7 = true := by decide +kernel
theorem col122_8 : column data initData cuts 122 8 = true := by decide +kernel
theorem col122_9 : column data initData cuts 122 9 = true := by decide +kernel
end TreeAudit.Fixed124

import TreeAudit.Cuts110
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed110
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col108_0 : column data initData cuts 108 0 = true := by decide +kernel
theorem col108_1 : column data initData cuts 108 1 = true := by decide +kernel
theorem col108_2 : column data initData cuts 108 2 = true := by decide +kernel
theorem col108_3 : column data initData cuts 108 3 = true := by decide +kernel
theorem col108_4 : column data initData cuts 108 4 = true := by decide +kernel
theorem col108_5 : column data initData cuts 108 5 = true := by decide +kernel
theorem col108_6 : column data initData cuts 108 6 = true := by decide +kernel
theorem col108_7 : column data initData cuts 108 7 = true := by decide +kernel
theorem col108_8 : column data initData cuts 108 8 = true := by decide +kernel
theorem col108_9 : column data initData cuts 108 9 = true := by decide +kernel
theorem col108_10 : column data initData cuts 108 10 = true := by decide +kernel
theorem col108_11 : column data initData cuts 108 11 = true := by decide +kernel
end TreeAudit.Fixed110

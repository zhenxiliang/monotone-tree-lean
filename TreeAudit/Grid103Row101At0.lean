import TreeAudit.Cuts103
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed103
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col101_0 : column data initData cuts 101 0 = true := by decide +kernel
theorem col101_1 : column data initData cuts 101 1 = true := by decide +kernel
theorem col101_2 : column data initData cuts 101 2 = true := by decide +kernel
theorem col101_3 : column data initData cuts 101 3 = true := by decide +kernel
theorem col101_4 : column data initData cuts 101 4 = true := by decide +kernel
theorem col101_5 : column data initData cuts 101 5 = true := by decide +kernel
theorem col101_6 : column data initData cuts 101 6 = true := by decide +kernel
theorem col101_7 : column data initData cuts 101 7 = true := by decide +kernel
theorem col101_8 : column data initData cuts 101 8 = true := by decide +kernel
theorem col101_9 : column data initData cuts 101 9 = true := by decide +kernel
theorem col101_10 : column data initData cuts 101 10 = true := by decide +kernel
end TreeAudit.Fixed103

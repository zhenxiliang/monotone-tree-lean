import TreeAudit.Cuts103
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed103
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col101_11 : column data initData cuts 101 11 = true := by decide +kernel
theorem col101_12 : column data initData cuts 101 12 = true := by decide +kernel
theorem col101_13 : column data initData cuts 101 13 = true := by decide +kernel
theorem col101_14 : column data initData cuts 101 14 = true := by decide +kernel
theorem col101_15 : column data initData cuts 101 15 = true := by decide +kernel
theorem col101_16 : column data initData cuts 101 16 = true := by decide +kernel
theorem col101_17 : column data initData cuts 101 17 = true := by decide +kernel
theorem col101_18 : column data initData cuts 101 18 = true := by decide +kernel
end TreeAudit.Fixed103

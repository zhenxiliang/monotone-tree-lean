import TreeAudit.Cuts100
import TreeAudit.GridParts
namespace TreeAudit.Fixed100
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col98_0 : column data initData cuts 98 0 = true := by decide +kernel
theorem col98_1 : column data initData cuts 98 1 = true := by decide +kernel
theorem col98_2 : column data initData cuts 98 2 = true := by decide +kernel
theorem col98_3 : column data initData cuts 98 3 = true := by decide +kernel
theorem col98_4 : column data initData cuts 98 4 = true := by decide +kernel
theorem col98_5 : column data initData cuts 98 5 = true := by decide +kernel
theorem col98_6 : column data initData cuts 98 6 = true := by decide +kernel
theorem col98_7 : column data initData cuts 98 7 = true := by decide +kernel
theorem col98_8 : column data initData cuts 98 8 = true := by decide +kernel
theorem col98_9 : column data initData cuts 98 9 = true := by decide +kernel
theorem col98_10 : column data initData cuts 98 10 = true := by decide +kernel
theorem col98_11 : column data initData cuts 98 11 = true := by decide +kernel
theorem col98_12 : column data initData cuts 98 12 = true := by decide +kernel
end TreeAudit.Fixed100

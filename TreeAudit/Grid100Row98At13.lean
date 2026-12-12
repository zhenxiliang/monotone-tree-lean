import TreeAudit.Cuts100
import TreeAudit.GridParts
namespace TreeAudit.Fixed100
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col98_13 : column data initData cuts 98 13 = true := by decide +kernel
theorem col98_14 : column data initData cuts 98 14 = true := by decide +kernel
theorem col98_15 : column data initData cuts 98 15 = true := by decide +kernel
theorem col98_16 : column data initData cuts 98 16 = true := by decide +kernel
theorem col98_17 : column data initData cuts 98 17 = true := by decide +kernel
theorem col98_18 : column data initData cuts 98 18 = true := by decide +kernel
theorem col98_19 : column data initData cuts 98 19 = true := by decide +kernel
end TreeAudit.Fixed100

import TreeAudit.Cuts87
import TreeAudit.GridParts
namespace TreeAudit.Fixed87
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col85_9 : column data initData cuts 85 9 = true := by decide +kernel
theorem col85_10 : column data initData cuts 85 10 = true := by decide +kernel
theorem col85_11 : column data initData cuts 85 11 = true := by decide +kernel
theorem col85_12 : column data initData cuts 85 12 = true := by decide +kernel
end TreeAudit.Fixed87

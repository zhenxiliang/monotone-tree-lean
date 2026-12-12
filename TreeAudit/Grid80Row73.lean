import TreeAudit.Cuts80
import TreeAudit.GridParts
namespace TreeAudit.Fixed80
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row73 : row data initData cuts 73 = true := by decide +kernel
theorem row74 : row data initData cuts 74 = true := by decide +kernel
theorem row75 : row data initData cuts 75 = true := by decide +kernel
theorem row76 : row data initData cuts 76 = true := by decide +kernel
end TreeAudit.Fixed80

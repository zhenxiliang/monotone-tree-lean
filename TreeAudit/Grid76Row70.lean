import TreeAudit.Cuts76
import TreeAudit.GridParts
namespace TreeAudit.Fixed76
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row70 : row data initData cuts 70 = true := by decide +kernel
theorem row71 : row data initData cuts 71 = true := by decide +kernel
theorem row72 : row data initData cuts 72 = true := by decide +kernel
end TreeAudit.Fixed76

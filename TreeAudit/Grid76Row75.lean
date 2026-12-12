import TreeAudit.Cuts76
import TreeAudit.GridParts
namespace TreeAudit.Fixed76
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row75 : row data initData cuts 75 = true := by decide +kernel
end TreeAudit.Fixed76

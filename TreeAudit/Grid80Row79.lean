import TreeAudit.Cuts80
import TreeAudit.GridParts
namespace TreeAudit.Fixed80
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row79 : row data initData cuts 79 = true := by decide +kernel
end TreeAudit.Fixed80

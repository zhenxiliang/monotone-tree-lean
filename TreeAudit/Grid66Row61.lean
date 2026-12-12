import TreeAudit.Cuts66
import TreeAudit.GridParts
namespace TreeAudit.Fixed66
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row61 : row data initData cuts 61 = true := by decide +kernel
theorem row62 : row data initData cuts 62 = true := by decide +kernel
end TreeAudit.Fixed66

import TreeAudit.Cuts63
import TreeAudit.GridParts
namespace TreeAudit.Fixed63
open TreeAudit.TauCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col61_0 : column data initData cuts 61 0 = true := by decide +kernel
theorem col61_1 : column data initData cuts 61 1 = true := by decide +kernel
theorem col61_2 : column data initData cuts 61 2 = true := by decide +kernel
theorem col61_3 : column data initData cuts 61 3 = true := by decide +kernel
end TreeAudit.Fixed63

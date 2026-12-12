import TreeAudit.Cuts66
import TreeAudit.GridParts
namespace TreeAudit.Fixed66
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col64_8 : column data initData cuts 64 8 = true := by decide +kernel
theorem col64_9 : column data initData cuts 64 9 = true := by decide +kernel
end TreeAudit.Fixed66

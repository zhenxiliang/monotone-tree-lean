import TreeAudit.Cuts93
import TreeAudit.GridParts
namespace TreeAudit.Fixed93
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row92 : row data initData cuts 92 = true := by decide +kernel
end TreeAudit.Fixed93

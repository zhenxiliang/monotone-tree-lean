import TreeAudit.Cuts90
import TreeAudit.GridParts
namespace TreeAudit.Fixed90
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row87 : row data initData cuts 87 = true := by decide +kernel
end TreeAudit.Fixed90

import TreeAudit.Cuts107
import TreeAudit.GridParts
namespace TreeAudit.Fixed107
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row101 : row data initData cuts 101 = true := by decide +kernel
theorem row102 : row data initData cuts 102 = true := by decide +kernel
theorem row103 : row data initData cuts 103 = true := by decide +kernel
theorem row104 : row data initData cuts 104 = true := by decide +kernel
end TreeAudit.Fixed107

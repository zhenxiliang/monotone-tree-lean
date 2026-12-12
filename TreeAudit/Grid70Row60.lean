import TreeAudit.Cuts70
import TreeAudit.GridRows
namespace TreeAudit.Fixed70
open TreeAudit.GridCalc
set_option maxHeartbeats 200000000
set_option maxRecDepth 42000
theorem row60 : row data initData cuts 60 = true := by decide +kernel
theorem row61 : row data initData cuts 61 = true := by decide +kernel
end TreeAudit.Fixed70

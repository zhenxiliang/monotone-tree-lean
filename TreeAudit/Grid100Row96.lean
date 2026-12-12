import TreeAudit.Cuts100
import TreeAudit.GridParts
namespace TreeAudit.Fixed100
open TreeAudit.GridCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row96 : row data initData cuts 96 = true := by decide +kernel
theorem row97 : row data initData cuts 97 = true := by decide +kernel
end TreeAudit.Fixed100

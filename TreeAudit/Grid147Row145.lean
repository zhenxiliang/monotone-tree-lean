import TreeAudit.Cuts147
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed147
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row145 : row data initData cuts 145 = true := by decide +kernel
theorem row146 : row data initData cuts 146 = true := by decide +kernel
end TreeAudit.Fixed147

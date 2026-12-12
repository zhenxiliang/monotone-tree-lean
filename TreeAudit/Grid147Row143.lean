import TreeAudit.Cuts147
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed147
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row143 : row data initData cuts 143 = true := by decide +kernel
theorem row144 : row data initData cuts 144 = true := by decide +kernel
end TreeAudit.Fixed147

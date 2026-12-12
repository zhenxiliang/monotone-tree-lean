import TreeAudit.Cuts198
import TreeAudit.CommonDone
namespace TreeAudit.Fixed198
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row190 : row data initData cuts 190 = true := by decide +kernel
theorem row191 : row data initData cuts 191 = true := by decide +kernel
theorem row192 : row data initData cuts 192 = true := by decide +kernel
theorem row193 : row data initData cuts 193 = true := by decide +kernel
end TreeAudit.Fixed198

import TreeAudit.Cuts154
import TreeAudit.CommonDone
namespace TreeAudit.Fixed154
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row123 : row data initData cuts 123 = true := by decide +kernel
theorem row124 : row data initData cuts 124 = true := by decide +kernel
theorem row125 : row data initData cuts 125 = true := by decide +kernel
theorem row126 : row data initData cuts 126 = true := by decide +kernel
theorem row127 : row data initData cuts 127 = true := by decide +kernel
theorem row128 : row data initData cuts 128 = true := by decide +kernel
end TreeAudit.Fixed154

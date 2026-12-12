import TreeAudit.Cuts168
import TreeAudit.CommonDone
namespace TreeAudit.Fixed168
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row128 : row data initData cuts 128 = true := by decide +kernel
theorem row129 : row data initData cuts 129 = true := by decide +kernel
theorem row130 : row data initData cuts 130 = true := by decide +kernel
theorem row131 : row data initData cuts 131 = true := by decide +kernel
theorem row132 : row data initData cuts 132 = true := by decide +kernel
theorem row133 : row data initData cuts 133 = true := by decide +kernel
end TreeAudit.Fixed168

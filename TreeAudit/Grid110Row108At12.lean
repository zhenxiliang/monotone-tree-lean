import TreeAudit.Cuts110
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed110
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col108_12 : column data initData cuts 108 12 = true := by decide +kernel
theorem col108_13 : column data initData cuts 108 13 = true := by decide +kernel
theorem col108_14 : column data initData cuts 108 14 = true := by decide +kernel
theorem col108_15 : column data initData cuts 108 15 = true := by decide +kernel
end TreeAudit.Fixed110

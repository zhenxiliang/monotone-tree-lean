import TreeAudit.Cuts113
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed113
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col111_13 : column data initData cuts 111 13 = true := by decide +kernel
theorem col111_14 : column data initData cuts 111 14 = true := by decide +kernel
theorem col111_15 : column data initData cuts 111 15 = true := by decide +kernel
theorem col111_16 : column data initData cuts 111 16 = true := by decide +kernel
theorem col111_17 : column data initData cuts 111 17 = true := by decide +kernel
theorem col111_18 : column data initData cuts 111 18 = true := by decide +kernel
end TreeAudit.Fixed113

import TreeAudit.Cuts113
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed113
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col111_0 : column data initData cuts 111 0 = true := by decide +kernel
theorem col111_1 : column data initData cuts 111 1 = true := by decide +kernel
theorem col111_2 : column data initData cuts 111 2 = true := by decide +kernel
theorem col111_3 : column data initData cuts 111 3 = true := by decide +kernel
theorem col111_4 : column data initData cuts 111 4 = true := by decide +kernel
theorem col111_5 : column data initData cuts 111 5 = true := by decide +kernel
theorem col111_6 : column data initData cuts 111 6 = true := by decide +kernel
theorem col111_7 : column data initData cuts 111 7 = true := by decide +kernel
theorem col111_8 : column data initData cuts 111 8 = true := by decide +kernel
theorem col111_9 : column data initData cuts 111 9 = true := by decide +kernel
theorem col111_10 : column data initData cuts 111 10 = true := by decide +kernel
theorem col111_11 : column data initData cuts 111 11 = true := by decide +kernel
theorem col111_12 : column data initData cuts 111 12 = true := by decide +kernel
end TreeAudit.Fixed113

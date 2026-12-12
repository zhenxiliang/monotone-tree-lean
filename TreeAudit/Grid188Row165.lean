import TreeAudit.Cuts188
import TreeAudit.CommonDone
namespace TreeAudit.Fixed188
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row165 : row data initData cuts 165 = true := by decide +kernel
theorem row166 : row data initData cuts 166 = true := by decide +kernel
theorem row167 : row data initData cuts 167 = true := by decide +kernel
theorem row168 : row data initData cuts 168 = true := by decide +kernel
theorem row169 : row data initData cuts 169 = true := by decide +kernel
theorem row170 : row data initData cuts 170 = true := by decide +kernel
end TreeAudit.Fixed188

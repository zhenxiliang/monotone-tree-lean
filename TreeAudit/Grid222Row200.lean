import TreeAudit.Cuts222
import TreeAudit.CommonDone
namespace TreeAudit.Fixed222
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row200 : row data initData cuts 200 = true := by decide +kernel
theorem row201 : row data initData cuts 201 = true := by decide +kernel
theorem row202 : row data initData cuts 202 = true := by decide +kernel
theorem row203 : row data initData cuts 203 = true := by decide +kernel
theorem row204 : row data initData cuts 204 = true := by decide +kernel
theorem row205 : row data initData cuts 205 = true := by decide +kernel
end TreeAudit.Fixed222

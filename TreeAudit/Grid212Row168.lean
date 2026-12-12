import TreeAudit.Cuts212
import TreeAudit.CommonDone
namespace TreeAudit.Fixed212
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row168 : row data initData cuts 168 = true := by decide +kernel
theorem row169 : row data initData cuts 169 = true := by decide +kernel
theorem row170 : row data initData cuts 170 = true := by decide +kernel
theorem row171 : row data initData cuts 171 = true := by decide +kernel
theorem row172 : row data initData cuts 172 = true := by decide +kernel
theorem row173 : row data initData cuts 173 = true := by decide +kernel
end TreeAudit.Fixed212

import TreeAudit.Cuts178
import TreeAudit.CommonDone
namespace TreeAudit.Fixed178
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row172 : row data initData cuts 172 = true := by decide +kernel
theorem row173 : row data initData cuts 173 = true := by decide +kernel
theorem row174 : row data initData cuts 174 = true := by decide +kernel
end TreeAudit.Fixed178

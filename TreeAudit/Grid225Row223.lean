import TreeAudit.Cuts225
import TreeAudit.CommonDone
namespace TreeAudit.Fixed225
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row223 : row data initData cuts 223 = true := by decide +kernel
theorem row224 : row data initData cuts 224 = true := by decide +kernel
end TreeAudit.Fixed225

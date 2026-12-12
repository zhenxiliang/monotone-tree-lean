import TreeAudit.Cuts242
import TreeAudit.CommonDone
namespace TreeAudit.Fixed242
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row223 : row data initData cuts 223 = true := by decide +kernel
theorem row224 : row data initData cuts 224 = true := by decide +kernel
theorem row225 : row data initData cuts 225 = true := by decide +kernel
theorem row226 : row data initData cuts 226 = true := by decide +kernel
theorem row227 : row data initData cuts 227 = true := by decide +kernel
end TreeAudit.Fixed242

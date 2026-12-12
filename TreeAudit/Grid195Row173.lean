import TreeAudit.Cuts195
import TreeAudit.CommonDone
namespace TreeAudit.Fixed195
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row173 : row data initData cuts 173 = true := by decide +kernel
theorem row174 : row data initData cuts 174 = true := by decide +kernel
theorem row175 : row data initData cuts 175 = true := by decide +kernel
theorem row176 : row data initData cuts 176 = true := by decide +kernel
theorem row177 : row data initData cuts 177 = true := by decide +kernel
theorem row178 : row data initData cuts 178 = true := by decide +kernel
end TreeAudit.Fixed195

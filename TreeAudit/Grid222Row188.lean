import TreeAudit.Cuts222
import TreeAudit.CommonDone
namespace TreeAudit.Fixed222
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row188 : row data initData cuts 188 = true := by decide +kernel
theorem row189 : row data initData cuts 189 = true := by decide +kernel
theorem row190 : row data initData cuts 190 = true := by decide +kernel
theorem row191 : row data initData cuts 191 = true := by decide +kernel
theorem row192 : row data initData cuts 192 = true := by decide +kernel
theorem row193 : row data initData cuts 193 = true := by decide +kernel
end TreeAudit.Fixed222

import TreeAudit.Cuts63
import TreeAudit.GridParts
namespace TreeAudit.Fixed63
open TreeAudit.TauCalc
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row50 : row data initData cuts 50 = true := by decide +kernel
theorem row51 : row data initData cuts 51 = true := by decide +kernel
theorem row52 : row data initData cuts 52 = true := by decide +kernel
theorem row53 : row data initData cuts 53 = true := by decide +kernel
theorem row54 : row data initData cuts 54 = true := by decide +kernel
theorem row55 : row data initData cuts 55 = true := by decide +kernel
theorem row56 : row data initData cuts 56 = true := by decide +kernel
end TreeAudit.Fixed63

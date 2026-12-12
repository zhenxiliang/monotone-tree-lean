import TreeAudit.Cuts127
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed127
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem row118 : row data initData cuts 118 = true := by decide +kernel
theorem row119 : row data initData cuts 119 = true := by decide +kernel
theorem row120 : row data initData cuts 120 = true := by decide +kernel
theorem row121 : row data initData cuts 121 = true := by decide +kernel
theorem row122 : row data initData cuts 122 = true := by decide +kernel
end TreeAudit.Fixed127

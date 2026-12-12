import TreeAudit.Cuts103
import TreeAudit.ReverseRows
namespace TreeAudit.Fixed103
open TreeAudit.Reverse
set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
theorem col101_19 : column data initData cuts 101 19 = true := by decide +kernel
theorem col101_20 : column data initData cuts 101 20 = true := by decide +kernel
end TreeAudit.Fixed103

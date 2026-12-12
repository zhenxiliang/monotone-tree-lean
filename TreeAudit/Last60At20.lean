import TreeAudit.Last60
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.PsiFixed
set_option maxRecDepth 52000
set_option maxHeartbeats 150000000
theorem end20 : segment terminalCheck 20 29 = true := by decide +kernel
end TreeAudit.Fixed60

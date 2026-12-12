import TreeAudit.Exhaustion
import TreeAudit.Proved225
import TreeAudit.Proved228
import TreeAudit.Proved232
import TreeAudit.Proved235
import TreeAudit.Proved239
import TreeAudit.Proved242
import TreeAudit.Proved245
import TreeAudit.Proved249
import TreeAudit.Proved252
import TreeAudit.Proved256
import TreeAudit.Proved259
import TreeAudit.Proved262
import TreeAudit.Proved266
import TreeAudit.Proved269
import TreeAudit.Proved272
import TreeAudit.Proved276
import TreeAudit.Proved279
import TreeAudit.Proved283
import TreeAudit.Proved286

namespace TreeAudit.Exhaustion
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem last_proved : Coverage.AllProved lastCases := by
  intro d hd
  simp only [lastCases,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Fixed225.one225
  · exact Fixed228.one228
  · exact Fixed232.one232
  · exact Fixed235.one235
  · exact Fixed239.one239
  · exact Fixed242.one242
  · exact Fixed245.one245
  · exact Fixed249.one249
  · exact Fixed252.one252
  · exact Fixed256.one256
  · exact Fixed259.one259
  · exact Fixed262.one262
  · exact Fixed266.one266
  · exact Fixed269.one269
  · exact Fixed272.one272
  · exact Fixed276.one276
  · exact Fixed279.one279
  · exact Fixed283.one283
  · exact Fixed286.one286

end TreeAudit.Exhaustion

import TreeAudit.Exhaustion
import TreeAudit.Proved161
import TreeAudit.Proved164
import TreeAudit.Proved168
import TreeAudit.Proved171
import TreeAudit.Proved174
import TreeAudit.Proved178
import TreeAudit.Proved181
import TreeAudit.Proved184
import TreeAudit.Proved188
import TreeAudit.Proved191
import TreeAudit.Proved195
import TreeAudit.Proved198
import TreeAudit.Proved201
import TreeAudit.Proved205
import TreeAudit.Proved208
import TreeAudit.Proved212
import TreeAudit.Proved215
import TreeAudit.Proved218
import TreeAudit.Proved222

namespace TreeAudit.Exhaustion
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem middle_proved : Coverage.AllProved middleCases := by
  intro d hd
  simp only [middleCases,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Fixed161.one161
  · exact Fixed164.one164
  · exact Fixed168.one168
  · exact Fixed171.one171
  · exact Fixed174.one174
  · exact Fixed178.one178
  · exact Fixed181.one181
  · exact Fixed184.one184
  · exact Fixed188.one188
  · exact Fixed191.one191
  · exact Fixed195.one195
  · exact Fixed198.one198
  · exact Fixed201.one201
  · exact Fixed205.one205
  · exact Fixed208.one208
  · exact Fixed212.one212
  · exact Fixed215.one215
  · exact Fixed218.one218
  · exact Fixed222.one222

end TreeAudit.Exhaustion

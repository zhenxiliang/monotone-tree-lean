import TreeAudit.Exhaustion
import TreeAudit.Proved60
import TreeAudit.Proved63
import TreeAudit.Proved66
import TreeAudit.Proved70
import TreeAudit.Proved73
import TreeAudit.Proved76
import TreeAudit.Proved80
import TreeAudit.Proved83
import TreeAudit.Proved87
import TreeAudit.Proved90
import TreeAudit.Proved93
import TreeAudit.Proved97
import TreeAudit.Proved100
import TreeAudit.Proved103
import TreeAudit.Proved107
import TreeAudit.Proved110
import TreeAudit.Proved113
import TreeAudit.Proved117
import TreeAudit.Proved120
import TreeAudit.Proved124
import TreeAudit.Proved127
import TreeAudit.Proved130
import TreeAudit.Proved134
import TreeAudit.Proved137
import TreeAudit.Proved140
import TreeAudit.Proved144
import TreeAudit.Proved147
import TreeAudit.Proved151
import TreeAudit.Proved154
import TreeAudit.Proved157

namespace TreeAudit.Exhaustion
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem first_proved : Coverage.AllProved firstCases := by
  intro d hd
  simp only [firstCases,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Fixed60.one60
  · exact Fixed63.one63
  · exact Fixed66.one66
  · exact Fixed70.one70
  · exact Fixed73.one73
  · exact Fixed76.one76
  · exact Fixed80.one80
  · exact Fixed83.one83
  · exact Fixed87.one87
  · exact Fixed90.one90
  · exact Fixed93.one93
  · exact Fixed97.one97
  · exact Fixed100.one100
  · exact Fixed103.one103
  · exact Fixed107.one107
  · exact Fixed110.one110
  · exact Fixed113.one113
  · exact Fixed117.one117
  · exact Fixed120.one120
  · exact Fixed124.one124
  · exact Fixed127.one127
  · exact Fixed130.one130
  · exact Fixed134.one134
  · exact Fixed137.one137
  · exact Fixed140.one140
  · exact Fixed144.one144
  · exact Fixed147.one147
  · exact Fixed151.one151
  · exact Fixed154.one154
  · exact Fixed157.one157

end TreeAudit.Exhaustion

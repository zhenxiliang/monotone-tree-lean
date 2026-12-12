import TreeAudit.Last60At0
import TreeAudit.Last60At10
import TreeAudit.Last60At20
namespace TreeAudit.Fixed60
open TreeAudit.MomentCheck
open TreeAudit.PsiFixed
set_option maxRecDepth 52000
set_option maxHeartbeats 150000000

theorem last_complete (k : ℕ) (hk : k < finalData.part.count) :
    lastItem data initData finalData rr dUpper jUpper k = true := by
  change k < 29 at hk
  by_cases a : k < 10
  · exact span end0 (by omega) a
  by_cases b : k < 20
  · exact span end10 (by omega) b
  exact span end20 (by omega) hk

theorem last_ready :
    ∃ mesh : Tau.Mesh init data.stop 0,
      (∀ k, val data.Q (data.moment data.stop 0) ≤ mesh.u k) ∧
      ∀ k, Moment.EndPay init (27/8) (val data.Q dUpper) (val data.Q jUpper)
        (val data.Q (data.mass data.stop 0)) (mesh.bin k).left (mesh.bin k).right
        (mesh.bin k).high (mesh.bin k).first := by
  have delta : init.δ = 83/100 := by
    change ((830:ℕ):ℝ)/1000 = 83/100
    norm_num
  exact final_grid checked init_ok (by decide +kernel) (q:=finalData) (rr:=rr)
    delta d_pos (fun hd h => cap hd (of_decide_eq_true h)) partition_ok last_complete
end TreeAudit.Fixed60

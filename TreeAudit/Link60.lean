import TreeAudit.Cap60

/-! Instantiate the abstract moment criterion at d=60. The only remaining
inputs are the nonterminal pages and terminal mesh and cost certificates. -/
namespace TreeAudit.Fixed60
open Finset hiding val
open PsiFixed PlanFixed
set_option maxHeartbeats 1500000

theorem regular_cost (t : ℕ) (ht : t ∈ Ico data.start data.stop)
    (l : ℕ) (hl : l ∈ Route.lengths P t) :
    Route.initialRate P (val data.Q initData.R0) (val data.Q (data.rate t l)) t l ≤
      suppliedRate t l := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp ht
  exact Program.mass_bound checked lo hi.le
    (Program.each_spec (Program.validPlan checked) mass_ok lo hi.le hl)

theorem terminal_mass :
    Route.initialRate P (val data.Q initData.R0) 1 data.stop 0 ≤
      val data.Q (data.mass data.stop 0) := by
  have hlo : data.start ≤ data.stop := P.ord
  have key : 0 ∈ Route.lengths P data.stop := by
    change 0 ∈ Route.lengths P P.stop
    simp [Route.lengths,P.terminal]
  have h := Program.mass_bound checked hlo le_rfl
    (Program.each_spec (Program.validPlan checked) mass_ok hlo le_rfl key)
  have hp : 0 < val data.Q (data.rate data.stop 0) :=
    div_pos (Nat.cast_pos.mpr (by decide +kernel)) (Nat.cast_pos.mpr (by decide +kernel))
  apply le_of_mul_le_mul_right _ hp
  rw [Route.initialRate,mul_one,mul_assoc]
  exact h

theorem embed_of_moment
    (grids : ∀ t ∈ Ico data.start data.stop, ∀ l ∈ Route.lengths P t,
      Nonempty (Moment.Grid init t l (val data.Q (data.moment t l)) (val data.Q (data.rate t l))))
    (mesh : Tau.Mesh init data.stop 0)
    (start : ∀ k, val data.Q (data.moment data.stop 0) ≤ mesh.u k)
    (pay : ∀ k, Moment.EndPay init (27/8) (val data.Q dUpper) (val data.Q jUpper)
      (val data.Q (data.mass data.stop 0)) (mesh.bin k).left (mesh.bin k).right
      (mesh.bin k).high (mesh.bin k).first)
    (endCost : 1+val data.Q muUpper*val data.Q jUpper ≤ Real.exp (suppliedRate data.stop 0)) :
    Embeds 60 80 := by
  have g : Moment.Final init (F.moment P.stop 0) (val data.Q initData.R0)
      (27/8) (val data.Q dUpper) (val data.Q muUpper) (val data.Q jUpper) :=
    ⟨mesh,start,_,terminal_mass,d_pos,smooth,mean,val_nn _ _,pay⟩
  exact Moment.criterion init F (SpectralFixed.widths data.start initData.q)
    (initData.widths_ok init_ok) (initData.space init_ok) init_spec beginning init_cost miss
    (fun t l => val data.Q (data.rate t l)) suppliedRate grids ⟨g⟩ regular_cost endCost sumBudget

end TreeAudit.Fixed60

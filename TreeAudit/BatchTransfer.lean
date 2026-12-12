import TreeAudit.BatchStep
import TreeAudit.BatchUnion

/-! One endpoint control for every active tag. For an earlier time we use
the suffix of the longer certified recurrence. Its coefficients increase
with the lag, so its initial value is also an admissible upper bound. -/
namespace TreeAudit.Batch.Recipe
open Finset hiding val
open Route Assemble PsiFixed Prefix Branch
open scoped Classical
noncomputable section
variable {r : Recipe} {F : Family r.n} {h₀ : ℝ} {b : Tag r.n}

def Facts.control (a : r.Facts) (c : r.Chosen F h₀) (hb : b ∈ targets (plan a.valid)) :
    Control (plan a.valid) (fees a.valid) (r.weight F) F b where
  W i _ _ := val r.Q (r.chain (r.target b.due) (b.due-i))
  x i _ _ := val r.Q (r.chain (r.target b.due) (b.due-(i+1)))
  terminal := by
    intro A _
    rw [Nat.sub_self,chain,amount,show r.target (r.target b.due) = r.target b.due by
      unfold target;omega]
    rfl
  pos := by intros;exact val_nn _ _
  average := by
    intro i _ _ A ha _ X hx
    obtain ⟨eq,sub,_⟩ := Tag.mem_ends.mp hx
    rw [sum_const,nsmul_eq_mul,card_sdiff sub,eq,ha]
  update := by
    intro i _ hi A ha hr X hx
    have v := a.valid
    have hk : 0 < kBound b i A := by unfold kBound Tag.childrenLimit;split <;>omega
    have m := a.mass_bound c hb hx ha hi hr
    refine (psi_mono _ (val_nn _ _) (mul_nonneg (Nat.cast_nonneg _)
      (path_nonneg hb (a.pos F) hx)) le_rfl m).trans ?_
    have e := (v.step_bound hk (r.chain (r.target b.due) (b.due-(i+1)))
      (v.support hb i A).2)
    apply e.trans
    apply FixedLine.val_mono
    rw [show b.due-i=b.due-(i+1)+1 by omega,chain]
    exact le_max_right _ _

theorem Facts.paid (a : r.Facts) (c : r.Chosen F h₀) (hb : b ∈ targets (plan a.valid)) :
    ∑ A ∈ F, (fees a.valid).first (r.weight F) b A ≤
      val r.Q (r.loss (r.target b.due)) := by
  have v := a.valid
  obtain ⟨lo,hi,len⟩ := v.tag_info hb
  have lt : r.j < b.due := v.fits.trans_le lo
  let P := val r.Q (r.chain (r.target b.due) (r.target b.due-r.j-1))
  let R := r.M * (r.δ+(r.D:ℝ)/1000)
  have pp : 0 ≤ P := val_nn _ _
  have nn : 0 ≤ R * P := mul_nonneg
    (mul_nonneg v.mp.le (add_nonneg a.dp.le (by positivity))) pp
  let z := a.control c hb
  have bound (A : Cube r.n) (_ : A ∈ F) (X : Cube r.n) (_ : X ∈ b.ends A) :
      z.x r.j A X ≤ P := by
    have ext : b.due ≤ r.target b.due := le_max_left _ _
    exact FixedLine.val_mono r.Q (chain_mono r _ (show b.due-(r.j+1) ≤ r.target b.due-r.j-1 by omega))
  have pay (E : Cube r.n) (he : E ∈ b.keys) :
      ∑ A ∈ F.filter (fun A => A ⊆ E), r.weight F E/r.weight F A * P ≤ R * P := by
    have he' : E.card ≤ r.h := (Tag.key_size hb he).trans_le (Tag.height_le hb)
    apply PrefixBridge.initial_charge c a.dp v.mp v.hlt.le he'
      (mul_nonneg a.dp.le (a.pos F E he').le) pp
    · unfold R;rw [mul_add]
    · rw [sub_zero,one_mul]
  have first := z.initial hb lt (a.kernel F) (a.pos F) c.realized nn
    (fun _ => P) (fun _ _ => pp) bound pay
  rw [len] at first
  exact first.trans (costUpper v a.cover a.fit lo hi)

theorem Facts.embeds (a : r.Facts) : Embeds (r.h+1) r.n := by
  obtain ⟨F,h₀,c⟩ := a.exists_chosen
  refine conclude a.valid a.checks a.steep (a.kernel F) c.realized ?_
  intro b hb
  have ht := a.valid.fits.trans_le (a.valid.tag_info hb).1
  refine ((fees a.valid).exp_first (a.kernel F) hb ht c.realized).trans ?_
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (a.paid c hb))
    ((fees a.valid).pos_D hb).le

theorem certified {d : ℕ} (h : r.ready d = true) : Embeds d (threshold d+1) := by
  obtain ⟨eq,dim,a⟩ := ready_sound h
  rw [dim,← eq]
  exact a.embeds

end
end TreeAudit.Batch.Recipe

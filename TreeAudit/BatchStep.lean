import TreeAudit.BatchCap
import TreeAudit.BatchScale

/-! Transfer from the integer recurrence to one endpoint of a tag. The
outer and inner support bounds have different child counts. -/
namespace TreeAudit.Batch.Recipe
open Finset hiding val
open Route Assemble PsiFixed Prefix Branch
open PrefixBridge (Reachable)
open scoped Classical
noncomputable section
variable {r : Recipe} {t i w k : ℕ} {F : Family r.n} {A X : Cube r.n}
  {h₀ : ℝ} {b : Tag r.n}

private theorem rational_bound {Q x m k : ℕ} (hQ : 0<Q) (hk : 0<k)
    (hnat : x*m < 2*Q*Q) :
    psi k (val Q x) (val Q m) ≤ val Q (up (2*x*Q*Q) (2*Q*Q-x*m)) := by
  have hreal : (x:ℝ)*m < 2*Q*Q := by exact_mod_cast hnat
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have ht : val Q m * val Q x < 2 := by
    unfold val
    rw [div_mul_div_comm,div_lt_iff₀ (by positivity)]
    nlinarith only [hreal]
  apply (psi_rational hk (val_nn Q x) (val_nn Q m) ht).trans
  apply le_trans _ (val_up hQ _ (Nat.sub_pos_of_lt hnat))
  apply le_of_eq
  rw [Nat.cast_sub hnat.le]
  push_cast
  have hneq := (sub_pos.mpr hreal).ne'
  rw [div_div,div_eq_div_iff (sub_pos.mpr ht).ne' (mul_ne_zero hneq hp.ne')]
  unfold val
  field_simp
  ring

theorem Valid.step_bound (v : r.Valid) (hk : 0<k) (x : ℕ)
    (kc : k = w+1 ∨ k = w+r.width t) :
    psi k (val r.Q x) (val r.Q (r.massAt t w)) ≤ val r.Q (r.step t w x) := by
  simp only [step]
  split
  · apply (poly_bound (a:=x) (m:=r.massAt t w) v.qpos hk
      (val_nn _ _) (val_nn _ _) le_rfl le_rfl).trans
    apply FixedLine.val_mono
    rcases kc with rfl|rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact rational_bound v.qpos hk (by omega)

theorem chain_mono (r : Recipe) (t : ℕ) : Monotone (r.chain t) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [chain]
  exact le_max_left _ _

theorem Valid.tag_info (v : r.Valid) (hb : b ∈ targets (plan v)) :
    r.start ≤ b.due ∧ b.due ≤ r.h ∧ b.length=r.len b.due := by
  have hl := Tag.length_mem hb
  have ht : b.due ≤ r.h := (valid_tag hb).2.1
  have lo : r.start ≤ b.due := by
    by_contra! bad
    rw [lengths_before v bad] at hl
    simp at hl
  rw [lengths_active v lo ht] at hl
  exact ⟨lo,ht,mem_singleton.mp hl⟩

theorem Valid.support (v : r.Valid) (hb : b ∈ targets (plan v)) (i : ℕ) (A : Cube r.n) :
    nBound b i A ≤ max ((b.due-i)*r.width (r.target b.due)) (b.due-i+1) ∧
      (kBound b i A=b.due-i+1 ∨ kBound b i A=b.due-i+r.width (r.target b.due)) := by
  rw [v.width_target,← (v.tag_info hb).2.2]
  unfold nBound kBound Tag.endsLimit Tag.childrenLimit
  split
  · exact ⟨le_max_left _ _,Or.inr rfl⟩
  · exact ⟨le_max_right _ _,Or.inl rfl⟩

theorem Valid.mass_upper (v : r.Valid) (ht : t ≤ r.h) (hi : i < t) :
    ((max ((t-i)*r.width (r.target t)) (t-i+1):ℕ):ℝ) *
      (scale (plan v) i (t-i) * val r.Q (r.limit (r.target t) (t-i))) ≤
      val r.Q (r.massAt (r.target t) (t-i)) := by
  have htu : r.target t ≤ r.h := v.target_le ht
  have tt : t ≤ r.target t := le_max_left _ _
  have den := ampPos v (show r.T ≤ r.target t from le_max_right _ _) htu
  have sm : r.n-r.target t+(t-i) ≤ r.n-i := by have := v.hlt;omega
  have ch := Nat.choose_pos (show t-i ≤ r.n-r.target t+(t-i) by omega)
  have hp : (0:ℝ)<((r.aden (r.target t)*(r.n-r.target t+(t-i)).choose (t-i):ℕ):ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos den ch)
  rw [massAt,Reverse.diagonal_eq]
  refine le_trans ?_ (val_up v.qpos _ (Nat.mul_pos den ch))
  have up := (scaleUpper v hi.le ht).trans (div_le_div_of_nonneg_left
    (Nat.cast_nonneg _) hp (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ sm))))
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right up (val_nn _ _)) (Nat.cast_nonneg _)).trans ?_
  unfold val
  push_cast
  exact le_of_eq (by ring)

theorem Facts.mass_bound (a : r.Facts) (c : r.Chosen F h₀)
    (hb : b ∈ targets (plan a.valid)) (hx : X ∈ b.ends A)
    (ha : A.card=i) (hi : i < b.due) (hr : Reachable F A) :
    (nBound b i A:ℝ) * path (plan a.valid) (r.weight F) b A X ≤
      val r.Q (r.massAt (r.target b.due) (b.due-i)) := by
  have v := a.valid
  obtain ⟨_,ht,hl⟩ := v.tag_info hb
  have sub := Subset.trans (Tag.mem_ends.mp hx).2.1 (b.roof_extends X)
  have he : (b.roof X).card ≤ r.h := (Tag.roof_size hb hx).trans_le (Tag.height_le hb)
  have hh : (b.roof X).card = b.due + if 2 ≤ r.len b.due then 1 else 0 := by
    rw [Tag.roof_size hb hx,Tag.height,Tag.many_iff hb,hl]
    split_ifs <;> omega
  have bound := a.ratio_bound c ht sub he hr ha hi hh
  refine le_trans ?_ (v.mass_upper ht hi)
  refine mul_le_mul (Nat.cast_le.mpr (v.support hb i A).1) ?_
    (path_nonneg hb (a.pos _) hx) (Nat.cast_nonneg _)
  rw [path,ha]
  exact mul_le_mul_of_nonneg_left bound (scale_nn _ _ _)

end
end TreeAudit.Batch.Recipe

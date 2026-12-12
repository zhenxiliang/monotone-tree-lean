import TreeAudit.BatchData

/-! Endpoint caps along the common backward recursion. For an early time,
replace (t,i) by (T,T-(t-i)). The lag stays fixed, the forced-coordinate
cost can only increase, and the number of possible continuations decreases. -/
namespace TreeAudit.Batch.Recipe
open Finset hiding val
open Route Assemble PsiFixed Prefix FixedLine
open PrefixBridge (Reachable)
open scoped Classical
noncomputable section
variable {r : Recipe} {t i w : ℕ} {F : Family r.n} {A E : Cube r.n} {h₀ : ℝ}

theorem Valid.len_target (v : r.Valid) (t : ℕ) : r.len (r.target t) = r.len t := by
  unfold target
  rcases le_total t r.T with h|h
  · rw [max_eq_right h]
    have s := v.start_pos.trans_le v.low
    unfold T at h s ⊢
    unfold len
    split_ifs <;> omega
  · rw [max_eq_left h]

theorem Valid.width_target (v : r.Valid) (t : ℕ) :
    r.width (r.target t) = Tag.width r.n t (r.len t) := by
  rw [width,v.len_target]
  rcases le_total t r.T with h|h
  · have hl := v.start_pos.trans_le v.low
    have lt : t < r.h := by unfold T at hl h;omega
    rw [Tag.width,Tag.width,if_neg (len_pos lt).ne',if_neg (len_pos lt).ne']
  · rw [target,max_eq_left h]

theorem Valid.target_le (_v : r.Valid) (ht : t ≤ r.h) : r.target t ≤ r.h :=
  max_le ht (Nat.sub_le _ _)

theorem Valid.capH_bound (v : r.Valid) (w : ℕ) : r.H^w ≤ val r.Q (r.capH w) := by
  have gp : 0 < r.g := by have := v.gmin;omega
  have qp : (0:ℝ)<r.Q := Nat.cast_pos.mpr v.qpos
  unfold H capH
  apply le_trans _ (val_up v.qpos _ (pow_pos gp _))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, div_pow,mul_div_assoc,mul_div_cancel_left₀ _ qp.ne']

theorem Facts.capG_bound (a : r.Facts) :
    1 + ((2:ℝ)^r.j/r.M)/r.δ ≤ val r.Q r.capG := by
  have dp : (0:ℝ) < r.delta := Nat.cast_pos.mpr a.deltaPos
  have v := a.valid
  have hp : (0:ℝ) < r.h := Nat.cast_pos.mpr v.hpos
  have np : (0:ℝ) < r.n := Nat.cast_pos.mpr (v.hpos.trans v.hlt)
  have qp : (0:ℝ) < r.Q := Nat.cast_pos.mpr v.qpos
  rw [capG,FeeFixed.val_add,val_eq _ v.qpos]
  refine add_le_add le_rfl ?_
  apply le_trans _ (val_up v.qpos _ (Nat.mul_pos a.deltaPos (pow_pos v.hpos _)))
  unfold M δ val
  push_cast
  rw [mul_pow,div_pow]
  exact le_of_eq (by field_simp;ring)

theorem Facts.capX_bound (a : r.Facts) (hi : i ≤ w) (hw : w ≤ r.h) :
    1 + ((1+Forced.xi (r.n-r.j) (r.h-r.j) (i-r.j))/2*((r.D:ℝ)/1000))/r.δ ≤
    val r.Q (r.capX w) := by
  have v := a.valid
  have cmp := Forced.xi_mono (Nat.sub_le_sub_right v.hlt.le r.j)
    (Nat.sub_le_sub_right hi r.j) (Nat.sub_le_sub_right hw r.j)
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (add_le_add le_rfl cmp) (by norm_num)) (by positivity)) a.dp.le)).trans ?_
  have hc : 0 < (r.h-r.j).choose (w-r.j) :=
    Nat.choose_pos (Nat.sub_le_sub_right hw r.j)
  have hp : 0 < HallFixed.bin (r.h-r.j) (w-r.j) := by rwa [HallFixed.bin_eq]
  have cp := Nat.cast_pos (α:=ℝ) |>.mpr hc
  have qp : (0:ℝ)<r.Q := Nat.cast_pos.mpr v.qpos
  have dp : (0:ℝ)<r.delta := Nat.cast_pos.mpr a.deltaPos
  simp only [capX,FeeFixed.val_add,val_eq _ v.qpos]
  refine add_le_add le_rfl ?_
  apply le_trans _ (val_up v.qpos _ (Nat.mul_pos (Nat.mul_pos (by decide : 0<2000) a.deltaPos) hp))
  rw [HallFixed.bin_eq,HallFixed.bin_eq]
  unfold δ val Forced.xi
  push_cast
  exact le_of_eq (by field_simp;ring)

theorem Facts.ratio_bound (a : r.Facts) (c : r.Chosen F h₀) (ht : t ≤ r.h)
    (sub : A ⊆ E) (he : E.card ≤ r.h) (hr : Reachable F A)
    (hi : A.card=i) (hit : i < t)
    (hE : E.card = t + if 2 ≤ r.len t then 1 else 0) :
    r.weight F E / r.weight F A ≤ val r.Q (r.limit (r.target t) (t-i)) := by
  have v := a.valid
  have ha := (card_le_card sub).trans he
  have bound := c.mean v hr ha
  simp only [limit,v.len_target]
  by_cases sh : t-i ≤ 28
  · rw [if_pos sh]
    refine (a.direct sub he F).trans ?_
    rw [hi,hE,show t+(if 2≤r.len t then 1 else 0)-i=t-i+(if 2≤r.len t then 1 else 0) by omega]
    exact v.capH_bound _
  rw [if_neg sh]
  split
  · refine (a.inverse ha he (bound.trans (min_le_right _ _))).trans ?_
    have tt : t ≤ r.target t := le_max_left _ _
    have up := v.target_le ht
    exact a.capX_bound (i:=A.card) (w:=r.target t-(t-i)) (by omega) (Nat.sub_le _ _ |>.trans up)
  · exact (a.inverse ha he (bound.trans (min_le_left _ _))).trans a.capG_bound

end
end TreeAudit.Batch.Recipe

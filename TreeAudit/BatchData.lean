import TreeAudit.BatchValid
import TreeAudit.PrefixStep

/-! A linear prefix with harmonic weight at the penultimate level. -/
namespace TreeAudit.Batch.Recipe
open Finset hiding val
open Route Assemble PsiFixed Prefix
open PrefixBridge (Reachable)
open scoped Classical
noncomputable section
variable {r : Recipe} {i : ℕ} {F : Family r.n} {A E : Cube r.n} {h₀ : ℝ}

def δ (r : Recipe) := val r.Q r.delta
def weight (r : Recipe) (F : Family r.n) := PrefixBridge.H F r.h r.L r.δ r.M
def Chosen (r : Recipe) (F : Family r.n) (h₀ : ℝ) :=
  Good r.n r.j r.h r.L r.δ r.M (r.M*((r.D:ℝ)/1000)) F h₀

theorem Facts.dp (a : r.Facts) : 0 < r.δ :=
  div_pos (Nat.cast_pos.mpr a.deltaPos) (Nat.cast_pos.mpr a.valid.qpos)

theorem Valid.hpos (v : r.Valid) : 0 < r.h := v.start_pos.trans_le v.start_le

theorem Valid.mp (v : r.Valid) : 0 < r.M :=
  pow_pos (mul_pos (by norm_num) (div_pos (Nat.cast_pos.mpr v.hpos)
    (Nat.cast_pos.mpr (v.hpos.trans v.hlt)))) _

theorem Facts.exists_chosen (a : r.Facts) : ∃ F h₀, r.Chosen F h₀ := by
  let q := SpectralFixed.widths r.j r.q
  obtain ⟨e⟩ := blocks_exist (q:=q) a.slots
  obtain ⟨m,h⟩ := exists_table r.n r.h r.L q
  rw [tableMean_eq] at h
  have v := a.valid
  refine ⟨_,_,good_of_moment e m (fun i => (a.narrow i i.isLt).1)
    (v.hpos.trans v.hlt) (a.fit.trans (v.start_le.trans v.hlt.le))
    (v.fits.le.trans v.start_le) v.hlt.le r.L a.dp v.mp (h.trans a.initial)⟩

theorem Facts.pos (a : r.Facts) (F : Family r.n) (A : Cube r.n) (ha : A.card ≤ r.h) :
    0 < r.weight F A :=
  PrefixBridge.H_pos F r.L a.dp a.valid.mp ha a.valid.hlt.le

theorem Valid.ceiling (v : r.Valid) (hi : i ≤ r.h) :
    PrefixBridge.stepCap r.n r.h r.L i ≤ r.H := by
  let z := ((r.n-i:ℕ):ℝ)
  have gp : (0:ℝ)<r.g := Nat.cast_pos.mpr (by have := v.gmin;omega)
  have hz : (r.g:ℝ) ≤ z := Nat.cast_le.mpr (Nat.sub_le_sub_left hi _)
  have den : 0 < z-r.L*r.g/((r.g:ℝ)+r.L) := by
    apply sub_pos.mpr
    refine lt_of_lt_of_le ?_ hz
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [sq_pos_of_pos gp]
  change z / (z-r.L*r.g/((r.g:ℝ)+r.L)) ≤ _
  rw [H,Nat.cast_add,div_le_div_iff₀ den gp]
  rw [mul_sub,mul_div_cancel₀ _ (by positivity : (r.g:ℝ)+r.L≠0)]
  linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg r.L)]

theorem Facts.kernel (a : r.Facts) (F : Family r.n) (i : ℕ) (_ : r.j ≤ i) (hi : i < r.h) :
    Kernel (rule a.valid i) (r.weight F) i := by
  have v := a.valid
  have lt := hi.trans v.hlt
  have h0 := v.H_pos
  have p : (0:ℝ) < ((r.n-i:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt lt)
  have ce : (rule v i).ceiling (r.n-i) = r.H := by
    rw [Rule.ceiling,room v hi.le]
    field_simp
  refine ⟨lt,?_,?_⟩
  · intro A ha
    rw [← ha]
    exact normalized_of_sum _ A
      (Swap.row_sum (Swap.smooth_pos F r.L a.dp v.mp) (by omega : A.card < r.h) v.hlt)
  · intro A ha S
    rw [Route.weight,ce]
    split
    · rename_i hS
      have he : S.card ≤ r.h := by rw [(Incidence.mem_upper.mp hS).2];omega
      refine ⟨(div_pos (a.pos _ _ he) (a.pos _ _ (by omega))).le,?_⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
      exact (Swap.smooth_transition F r.L a.dp v.mp (by omega : A.card < r.h)
        v.hlt (mem_compl.mp hx)).trans (v.ceiling (by omega))
    · exact ⟨le_rfl,h0.le⟩

theorem Facts.direct (a : r.Facts) (sub : A ⊆ E) (he : E.card ≤ r.h) (F : Family r.n) :
    r.weight F E / r.weight F A ≤ r.H^(E.card-A.card) := by
  have v := a.valid
  refine (PrefixBridge.direct F r.L a.dp v.mp v.hlt sub he).trans ?_
  unfold PrefixBridge.productCap
  have hm : ∏ _k ∈ range (E.card-A.card), r.H = r.H^(E.card-A.card) := by simp
  rw [← hm]
  refine prod_le_prod ?_ ?_
  · intro k hk
    have i : A.card+k ≤ r.h := by have := mem_range.mp hk;omega
    have p : (0:ℝ) < ((r.n-r.h:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt v.hlt)
    apply div_nonneg (Nat.cast_nonneg _)
    apply sub_nonneg.mpr
    refine le_trans ?_ (Nat.cast_le.mpr (Nat.sub_le_sub_left i r.n))
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [sq_nonneg (((r.n-r.h:ℕ):ℝ))]
  · intro k hk
    exact v.ceiling (by have := mem_range.mp hk;omega)

theorem Facts.inverse (a : r.Facts) (ha : A.card ≤ r.h) (he : E.card ≤ r.h)
    {W : ℝ} (bound : hatMean F A r.h r.L r.M ≤ W) :
    r.weight F E / r.weight F A ≤ 1 + W/r.δ := by
  have hm := a.valid.mp
  have hd := a.dp
  have hh := a.valid.hlt.le
  have hp := Swap.smooth_pos F r.L hd hm
  have hi := Swap.cond_inverse hp
    (add_pos_of_pos_of_nonneg hd (hatMean_nonneg F A r.h r.L hm)) ha hh
    (sum_smoothed F r.L r.δ r.M ha hh).le
  have pay : r.δ * r.weight F E ≤ 1 := by
    have p := Swap.smooth_pay F r.L hd hm he hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((mul_nonneg (Nat.cast_nonneg _) (a.pos F E he).le).trans p) hm)
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left hi (a.pos F E he).le).trans ?_
  change r.weight F E * _ ≤ _
  have w0 := (hatMean_nonneg _ _ _ _ hm).trans bound
  refine (mul_le_mul ((le_div_iff₀ hd).mpr (by rwa [mul_comm])) (add_le_add le_rfl bound)
    (add_nonneg hd.le (hatMean_nonneg _ _ _ _ hm)) (by positivity : 0≤1/r.δ)).trans ?_
  exact le_of_eq (by field_simp)

theorem Chosen.mean (c : r.Chosen F h₀) (v : r.Valid)
    (hr : Reachable F A) (ha : A.card ≤ r.h) :
    hatMean F A r.h r.L r.M ≤ min ((2:ℝ)^r.j/r.M)
      ((1+Forced.xi (r.n-r.j) (r.h-r.j) (A.card-r.j))/2*((r.D:ℝ)/1000)) := by
  obtain ⟨X,hX,hsub⟩ := hr
  have hx := (realized_info c.realized).1 X hX
  have hj : r.j ≤ A.card := hx ▸ card_le_card hsub
  have forced := c.forced X hX (A \ X) disjoint_sdiff (by rw [card_sdiff hsub,hx];omega)
  rw [union_sdiff_of_subset hsub,card_sdiff hsub,hx,mul_div_cancel_left₀ _ v.mp.ne'] at forced
  exact forced

end
end TreeAudit.Batch.Recipe

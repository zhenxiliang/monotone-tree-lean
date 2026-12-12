import TreeAudit.BatchCheck
import TreeAudit.BatchPlan
import TreeAudit.LinePathScale

/-! Uniform amplification control for a batch recipe. The global product
starts at T because every earlier factor is exactly one. -/
namespace TreeAudit.Batch.Recipe
open Finset hiding val
open Route PsiFixed HallFixed SpectralFixed
noncomputable section
variable {r : Recipe} (v : r.Valid) {i t : ℕ}
set_option maxHeartbeats 800000

include v in
private theorem free_bound (hi : i ≤ r.h) :
    r.slack i * (r.g+r.L) < r.span i := by
  have hg : (0:ℝ) < r.g := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) v.gmin)
  have h := (rule v i).slack_lt
  rw [sl,room v hi,lt_div_iff₀ v.H_pos,H,←mul_div_assoc,div_lt_iff₀ hg] at h
  unfold span
  exact_mod_cast h

include v in
theorem ampPos (_low : r.T ≤ t) (high : t ≤ r.h) : 0 < r.aden t := by
  rw [aden,product_eq]
  apply prod_pos
  intro k hk
  have step := mem_range.mp hk
  exact Nat.sub_pos_of_lt (free_bound v (by omega))

theorem amp_eq (hi : i ≤ r.h) :
    (rule v i).amp = (r.span i:ℝ)/(r.free i:ℝ) := by
  have hg : (0:ℝ) < r.g := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) v.gmin)
  have pos := sub_pos.mpr (rule v i).slack_lt
  rw [sl,room v hi] at pos
  have d : 0 < (r.free i:ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (free_bound v hi))
  rw [Rule.amp,sl,room v hi,div_eq_div_iff pos.ne' d.ne']
  rw [free,Nat.cast_sub (free_bound v hi).le,span,H]
  push_cast
  field_simp
  ring_nf
  simp

private theorem amp_early (ht : t ≤ r.T) :
    (∏ k ∈ Ico 0 t, (rule v k).amp) = 1 := by
  apply prod_eq_one
  intro k hk
  have klt := (mem_Ico.mp hk).2
  unfold T at ht
  have one : r.len k=1 := by unfold len;split_ifs <;> omega
  apply Rule.amp_zero
  rw [sl,slack,one]
  norm_num

private theorem amp_prod (ht : t ≤ r.h) :
    (∏ k ∈ Ico 0 t, (rule v k).amp) = (r.anum (r.target t):ℝ)/r.aden (r.target t) := by
  have prod : (∏ k ∈ Ico 0 t, (rule v k).amp) =
      ∏ k ∈ Ico r.T (r.target t), (rule v k).amp := by
    unfold target
    rcases le_total t r.T with h|h
    · rw [max_eq_right h,amp_early v h,Ico_self,prod_empty]
    · rw [max_eq_left h,←prod_Ico_consecutive _ (Nat.zero_le r.T) h,amp_early v le_rfl,one_mul]
  rw [prod,prod_Ico_eq_prod_range,anum,aden,product_eq,product_eq,
    Nat.cast_prod,Nat.cast_prod,←prod_div_distrib]
  apply prod_congr rfl
  intro k hk
  have ms : r.target t ≤ r.h := max_le ht (Nat.sub_le _ _)
  have s := mem_range.mp hk
  exact amp_eq v (by omega)

theorem scaleUpper (hi : i ≤ t) (ht : t ≤ r.h) :
    Route.scale (plan v) i (t-i) ≤ ((2^(t-i)*r.anum (r.target t):ℕ):ℝ) /
      ((r.aden (r.target t)*((r.n-i).choose (t-i)):ℕ):ℝ) := by
  have gain (k) : 1 ≤ (rule v k).amp :=
    (one_le_div (sub_pos.mpr (rule v k).slack_lt)).mpr (sub_le_self _ (rule v k).slack_nn)
  have a : (∏ k ∈ Ico i t, (rule v k).amp) ≤ ∏ k ∈ Ico 0 t, (rule v k).amp := by
    rw [←prod_Ico_consecutive _ (Nat.zero_le i) hi]
    exact le_mul_of_one_le_left (prod_pos (fun _ _ => Rule.amp_pos _)).le
      (by simpa using (prod_le_prod (s:=Ico 0 i) (f:=fun _ => (1:ℝ))
        (fun _ _ => zero_le_one) (fun k _ => gain k)))
  rw [amp_prod v ht,prod_Ico_eq_prod_range] at a
  rw [Route.scale,prod_mul_distrib,prod_const,card_range,
    Nat.cast_mul,Nat.cast_mul,←div_div,mul_div_assoc _ (r.anum (r.target t):ℝ),Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (2:ℝ)^(t-i)))
    (Nat.cast_nonneg _)

private def keySize (r : Recipe) (t : ℕ) :=
  keyCount r.n t (r.len t) * reuse r.j t (r.len t)

private def proxy (r : Recipe) (t : ℕ) :=
  if t = r.T then 2*(t+1-r.j) else keySize r t

private def firstFactor (r : Recipe) (t c : ℕ) : ℝ :=
  (c:ℝ)*2^(t-r.j) / ((r.n-r.j).choose (t-r.j):ℝ)

include v in
private theorem early_factor (cov : r.cover=true) (fit : 2*r.j ≤ r.start)
    (lo : r.start ≤ t) (hi : t ≤ r.T) :
    firstFactor r t (keySize r t) ≤ firstFactor r r.T (proxy r r.T) := by
  have hT := (show r.T ≤ r.h from Nat.sub_le _ _).trans v.hlt.le
  have hleft : LineEndpoint.u r.n r.start r.j ≤ LineEndpoint.u r.n r.T r.j := by
    have hd (a : ℕ) (ha : a ≤ r.n) :
        (0:ℝ) < (r.n-r.j).choose (a-r.j) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right ha _))
    rw [LineEndpoint.u,LineEndpoint.u,div_le_div_iff₀ (hd _ (v.low.trans hT)) (hd _ hT)]
    simp only [cover,decide_eq_true_eq,HallFixed.bin_eq] at cov
    exact_mod_cast cov
  have ht := LinePathScale.max_time v.fits.le lo hi hT
  rw [max_eq_right hleft] at ht
  have len_eq : r.len t=1 := by
    have st := v.start_pos
    unfold T at hi
    unfold len;split_ifs <;> omega
  have bound : (keySize r t:ℝ) ≤ 2*((t+1-r.j:ℕ):ℝ) := by
    have same : keySize r t = t+1 := by simp [keySize,keyCount,reuse,len_eq]
    rw [same]
    exact_mod_cast (show t+1 ≤ 2*(t+1-r.j) by omega)
  rw [firstFactor,firstFactor,proxy,if_pos rfl,Nat.cast_mul,Nat.cast_ofNat]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bound
    (by positivity : 0≤(2:ℝ)^(t-r.j))) (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc (2:ℝ) ((r.T+1-r.j:ℕ):ℝ),mul_div_assoc,
    mul_div_assoc (2:ℝ) (((r.T+1-r.j:ℕ):ℝ)*2^(r.T-r.j))]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

private theorem first_bound (cov : r.cover=true) (fit : 2*r.j ≤ r.start)
    (lo : r.start ≤ t) (hi : t ≤ r.h) :
    (keySize r t:ℝ) * Route.scale (plan v) r.j (t-r.j) ≤
      firstFactor r (r.target t) (proxy r (r.target t)) *
        ((r.anum (r.target t):ℝ)/r.aden (r.target t)) := by
  have core : firstFactor r t (keySize r t) ≤
      firstFactor r (r.target t) (proxy r (r.target t)) := by
    unfold target
    rcases le_or_gt t r.T with e|e
    · rw [max_eq_right e]
      exact early_factor v cov fit lo e
    · rw [max_eq_left e.le,proxy,if_neg e.ne']
  apply (mul_le_mul_of_nonneg_left (scaleUpper v (v.fits.le.trans lo) hi)
    (Nat.cast_nonneg (keySize r t))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right core (by positivity :
    0 ≤ (r.anum (r.target t):ℝ)/r.aden (r.target t)))
  rw [firstFactor,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,div_mul_div_comm]
  rw [mul_comm (r.aden (r.target t):ℝ),←mul_div_assoc,mul_assoc]

include v in
private theorem loss_bound (lo : r.T ≤ t) (hi : t ≤ r.h) :
    firstFactor r t (proxy r t) * ((r.anum t:ℝ)/r.aden t) *
      (r.M*(val r.Q r.delta+(r.D:ℝ)/1000) * val r.Q (r.chain t (t-r.j-1))) ≤
        val r.Q (r.loss t) := by
  have hq := v.qpos
  have hn : 0 < r.n := by have := v.size;omega
  have hd := ampPos v lo hi
  have hc : 0 < (r.n-r.j).choose (t-r.j) :=
    Nat.choose_pos (Nat.sub_le_sub_right (hi.trans v.hlt.le) _)
  have hD : 0 < r.rawD t*r.Q := by
    rw [rawD,bin_eq];positivity
  apply le_trans _ (val_up hq _ hD)
  apply le_of_eq
  have e : r.rawN t = proxy r t * 2^(t-r.j) * r.anum t * (2*r.h)^r.j *
      (r.delta*1000+r.D*r.Q) := rfl
  rw [e,firstFactor,rawD,bin_eq,M,←mul_div_assoc (2:ℝ),div_pow]
  unfold val
  push_cast
  field_simp
  ring

theorem costUpper (cov : r.cover=true) (fit : 2*r.j ≤ r.start)
    (lo : r.start ≤ t) (hi : t ≤ r.h) :
    initialRate (plan v) (r.M*(val r.Q r.delta+(r.D:ℝ)/1000))
      (val r.Q (r.chain (r.target t) (r.target t-r.j-1))) t (r.len t) ≤
      val r.Q (r.loss (r.target t)) := by
  apply le_trans _ (loss_bound v (le_max_right t r.T)
    (max_le hi (show r.T ≤ r.h from Nat.sub_le _ _)))
  rw [initialRate,←Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right (first_bound v cov fit lo hi)
  unfold M val
  positivity

end
end TreeAudit.Batch.Recipe

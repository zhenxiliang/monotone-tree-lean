import TreeAudit.TauCoupling
import Mathlib.Algebra.BigOperators.Intervals

/-! Drawing without replacement. Visits to points already in T contribute
zero to the total increment. All bounds apply even when the union exceeds h. -/
namespace TreeAudit.Tau
open Finset Swap
open scoped Classical
noncomputable section
variable {n h e L : ℕ} {A T E : Cube n} {X : Cube n → ℝ} {b : ℝ}

def factor (n L i e : ℕ) : ℝ :=
  ∏ k ∈ Ico i e, (1+(L:ℝ)/((n-k:ℕ):ℝ))

theorem factor_one (n L i e : ℕ) : 1 ≤ factor n L i e := by
  unfold factor
  simpa only [prod_const_one] using (prod_le_prod (s:=Ico i e) (f:=fun _ => (1:ℝ))
    (g:=fun k => 1+(L:ℝ)/((n-k:ℕ):ℝ)) (fun _ _ => zero_le_one)
    (fun k _ => le_add_of_nonneg_right (by positivity)))

def Increments (E : Cube n) (X : Cube n → ℝ) (b : ℝ) (L : ℕ) : Prop :=
  ∀ V, E ⊆ V → ∑ x ∈ Vᶜ, (X (insert x V)-X V) ≤ (L:ℝ)*(X V-b)

theorem union_step (inc : Increments E X b L) (sub : E ⊆ T) (A : Cube n) :
    ∑ x ∈ Aᶜ, (X (T ∪ insert x A)-X (T ∪ A)) ≤ (L:ℝ)*(X (T ∪ A)-b) := by
  apply le_trans _ (inc (T ∪ A) (sub.trans subset_union_left))
  simp only [union_insert]
  apply le_of_eq
  symm
  apply sum_subset
  · exact fun y hy => mem_compl.mpr (fun h => mem_compl.mp hy (mem_union_right _ h))
  intro y _ hy
  rw [insert_eq_of_mem (not_not.mp (fun no => hy (mem_compl.mpr no))),sub_self]

theorem growth (inc : Increments E X b L) (sub : E ⊆ T) (ha : A.card ≤ e) (he : e < n) :
    mean e A (fun B => X (T ∪ B)) ≤ b + factor n L A.card e * (X (T ∪ A)-b) := by
  generalize hs : A.card = i at ha
  induction ha using Nat.decreasingInduction generalizing A with
  | self =>
    rw [← hs,mean_same]
    simp [factor]
  | of_succ i hi ih =>
    have lt : A.card < e := by omega
    have hp : (0:ℝ) < (n-A.card:ℕ) := Nat.cast_pos.mpr (by omega)
    apply le_of_mul_le_mul_left _ hp
    rw [← mean_step _ lt he]
    let r := factor n L (A.card+1) e
    have hr : 0 ≤ r := zero_le_one.trans (factor_one _ _ _ _)
    have hsum : ∑ x ∈ Aᶜ, mean e (insert x A) (fun B => X (T ∪ B)) ≤
        ∑ x ∈ Aᶜ, (b + r * (X (T ∪ insert x A)-b)) := by
      refine sum_le_sum fun x hx => ?_
      have hx' : (insert x A).card = A.card+1 := card_insert_of_not_mem (mem_compl.mp hx)
      simpa only [hx',r,hs] using ih (A:=insert x A) (hx'.trans (congrArg Nat.succ hs))
    refine hsum.trans ?_
    have step := union_step inc sub A
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin] at step
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin]
    have fe : factor n L A.card e = (1+(L:ℝ)/(n-A.card:ℕ))*r :=
      prod_eq_prod_Ico_succ_bot lt _
    rw [← hs,fe]
    apply le_trans _ (le_of_eq (show ((n-A.card:ℕ):ℝ)*b +
        r * (((n-A.card:ℕ):ℝ)*(X (T ∪ A)-b) + L*(X (T ∪ A)-b)) =
        ((n-A.card:ℕ):ℝ)*(b+(1+(L:ℝ)/(n-A.card:ℕ))*r*(X (T ∪ A)-b)) by
      field_simp;ring))
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hr)
    linarith only [step]

theorem inverse_growth (inc : Increments E X b L) (hp : ∀ V, 0 < X V) (hb : 0<b)
    (low : ∀ V, E ⊆ V → b ≤ X V)
    (sub : A ⊆ E) (he : E.card < n) (ht : E ⊆ T) :
    (b + factor n L A.card E.card * (X T-b))⁻¹ ≤
      mean E.card A (fun B => (X (T ∪ B))⁻¹) := by
  have avg := growth inc ht (card_le_card sub) he
  rw [union_eq_left.mpr (sub.trans ht)] at avg
  have rp := zero_le_one.trans (factor_one n L A.card E.card)
  have pos := add_pos_of_pos_of_nonneg hb (mul_nonneg rp (sub_nonneg.mpr (low T ht)))
  have hc : (0:ℝ) < (supersets E.card A).card :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup (card_le_card sub) he.le))
  unfold mean at avg ⊢
  rw [le_div_iff₀ hc,mul_comm,← div_eq_mul_inv]
  exact reciprocal_mean _ (fun B => X (T ∪ B)) pos (fun _ _ => hp _)
    (by rw [mul_comm];exact (div_le_iff₀ hc).mp avg)

end
end TreeAudit.Tau

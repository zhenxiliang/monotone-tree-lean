import TreeAudit.CompactLongControl
import TreeAudit.CompactLongShape

/-! Uniform control of the amplification factors in C3. Use
∏(1−xᵢ) ≥ 1−∑ xᵢ and sum all possible slacks before the target. -/
namespace TreeAudit.CompactLongAmp
open Finset TreeAudit.CompactBands TreeAudit.CompactPathScale TreeAudit.Route TreeAudit.CompactLongShape
noncomputable section
variable {n d i j t B : ℕ} {p : Plan n} {f : Fees p}

theorem complement (x : ℕ → ℝ) (S : Finset ℕ) (hh : ∀ i, 0 ≤ x i ∧ x i < 1) :
    1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1-x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have p := hh i
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr p.2.le)
    have m := mul_nonneg p.1 (sum_nonneg (s:=S) (fun i _ => (hh i).1))
    linarith only [h,m]

theorem slack_sum (ht : t ≤ d-1) :
    ∑ k ∈ Ico i t, slack d k ≤ 25 := by
  let one := fun a k : ℕ => if d ≤ k+a then (1:ℝ) else 0
  have count (a : ℕ) (ha : 1 ≤ a) :
      ∑ k ∈ Ico i t, one a k ≤ ((a-1:ℕ):ℝ) := by
    have sub : (Ico i t).filter (fun k => d ≤ k+a) ⊆ Ico (d-a) (d-1) := by
      intro k hk
      rw [mem_filter,mem_Ico] at hk
      rw [mem_Ico];omega
    have h := (card_le_card sub).trans
      (show (Ico (d-a) (d-1)).card ≤ a-1 by rw [Nat.card_Ico];omega)
    unfold one
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr h
  have step (k : ℕ) : slack d k = 2*one 8 k+2*one 3 k+7*one 2 k := by
    unfold slack one
    split_ifs <;> norm_num <;> omega
  simp_rw [step]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  have h1 := count 8 (by decide)
  have h2 := count 3 (by decide)
  have h3 := count 2 (by decide)
  norm_num at h1 h2 h3
  linarith

theorem amp_bound (spec : Spec d j p f) (hn : 900 ≤ n)
    (hg : Z*n ≤ (n:ℝ)-d) (hi : j ≤ i) (ht : t ≤ d-1) :
    ∏ k ∈ Ico i t, (p.rule k).amp ≤ 1174/1000 := by
  let w := fun k => (p.rule k).slack / (p.rule k).room
  have hw (k : ℕ) : 0 ≤ w k ∧ w k < 1 :=
    ⟨div_nonneg (p.rule k).slack_nn (p.rule k).room_pos.le,
      (div_lt_one (p.rule k).room_pos).mpr (p.rule k).slack_lt⟩
  have low : 169 ≤ Z*n/H := by
    have hn' : (900:ℝ) ≤ n := by exact_mod_cast hn
    unfold Z H; norm_num;linarith
  have point (k : ℕ) (hk : k ∈ Ico i t) : w k ≤ slack d k / 169 := by
    obtain ⟨hl,hh⟩ := mem_Ico.mp hk
    have hki : k ∈ Ico j (d-1) := mem_Ico.mpr ⟨by omega,by omega⟩
    have hroom : 169 ≤ (p.rule k).room := by
      rw [spec.room _ hki]
      apply low.trans
      apply div_le_div_of_nonneg_right _ (by norm_num [H])
      have hd' : (d:ℝ) ≤ n := by
        have hz : 0 ≤ Z * n := by unfold Z;positivity
        linarith
      have hd : d ≤ n := by exact_mod_cast hd'
      have hkd : (k:ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
      rw [Nat.cast_sub (show k ≤ n by omega)]
      linarith
    rw [← spec.sl _ hki]
    exact div_le_div_of_nonneg_left (p.rule k).slack_nn (by norm_num) hroom
  have hs := sum_le_sum point
  simp only [div_eq_mul_inv,← sum_mul] at hs
  have hprod := complement w (Ico i t) hw
  have hform (k : ℕ) : ((p.rule k).amp)⁻¹ = 1-w k := by
    have r := (p.rule k).room_pos
    unfold Rule.amp w
    rw [inv_div]
    field_simp
  simp_rw [← hform] at hprod
  rw [prod_inv_distrib] at hprod
  have pos : 0 < ∏ k ∈ Ico i t, (p.rule k).amp := prod_pos (fun _ _ => Rule.amp_pos _)
  rw [← inv_le_inv₀ (by norm_num : (0:ℝ) < 1174/1000) pos]
  refine le_trans ?_ hprod
  norm_num at hs ⊢
  linarith only [hs,slack_sum (i:=i) ht]

theorem group_sum (ht : t ≤ d-2) :
    ∑ k ∈ Ico i t, slack d k ≤ 14 := by
  let one := fun a k : ℕ => if d ≤ k+a then (1:ℝ) else 0
  have count (a : ℕ) (ha : 1 ≤ a) :
      ∑ k ∈ Ico i t, one a k ≤ ((a-2:ℕ):ℝ) := by
    have sub : (Ico i t).filter (fun k => d ≤ k+a) ⊆ Ico (d-a) (d-2) := by
      intro k hk
      rw [mem_filter,mem_Ico] at hk
      rw [mem_Ico];omega
    have h := (card_le_card sub).trans
      (show (Ico (d-a) (d-2)).card ≤ a-2 by rw [Nat.card_Ico];omega)
    unfold one
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr h
  have step (k : ℕ) : slack d k = 2*one 8 k+2*one 3 k+7*one 2 k := by
    unfold slack one
    split_ifs <;> norm_num <;> omega
  simp_rw [step]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  have h1 := count 8 (by decide)
  have h2 := count 3 (by decide)
  have h3 := count 2 (by decide)
  norm_num at h1 h2 h3
  linarith

theorem group_bound (spec : Spec d j p f) (hn : 900 ≤ n)
    (hg : Z*n ≤ (n:ℝ)-d) (hi : j ≤ i) (ht : t ≤ d-2) :
    ∏ k ∈ Ico i t, (p.rule k).amp ≤ 1092/1000 := by
  let w := fun k => (p.rule k).slack / (p.rule k).room
  have hw (k : ℕ) : 0 ≤ w k ∧ w k < 1 :=
    ⟨div_nonneg (p.rule k).slack_nn (p.rule k).room_pos.le,
      (div_lt_one (p.rule k).room_pos).mpr (p.rule k).slack_lt⟩
  have low : 169 ≤ Z*n/H := by
    have hn' : (900:ℝ) ≤ n := by exact_mod_cast hn
    unfold Z H; norm_num;linarith
  have point (k : ℕ) (hk : k ∈ Ico i t) : w k ≤ slack d k / 169 := by
    obtain ⟨hl,hh⟩ := mem_Ico.mp hk
    have hki : k ∈ Ico j (d-1) := mem_Ico.mpr ⟨by omega,by omega⟩
    have hroom : 169 ≤ (p.rule k).room := by
      rw [spec.room _ hki]
      apply low.trans
      apply div_le_div_of_nonneg_right _ (by norm_num [H])
      have hd' : (d:ℝ) ≤ n := by
        have hz : 0 ≤ Z * n := by unfold Z;positivity
        linarith
      have hd : d ≤ n := by exact_mod_cast hd'
      have hkd : (k:ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
      rw [Nat.cast_sub (show k ≤ n by omega)]
      linarith
    rw [← spec.sl _ hki]
    exact div_le_div_of_nonneg_left (p.rule k).slack_nn (by norm_num) hroom
  have hs := sum_le_sum point
  simp only [div_eq_mul_inv,← sum_mul] at hs
  have hprod := complement w (Ico i t) hw
  have hform (k : ℕ) : ((p.rule k).amp)⁻¹ = 1-w k := by
    have r := (p.rule k).room_pos
    unfold Rule.amp w
    rw [inv_div]
    field_simp
  simp_rw [← hform] at hprod
  rw [prod_inv_distrib] at hprod
  have pos : 0 < ∏ k ∈ Ico i t, (p.rule k).amp := prod_pos (fun _ _ => Rule.amp_pos _)
  rw [← inv_le_inv₀ (by norm_num : (0:ℝ) < 1092/1000) pos]
  refine le_trans ?_ hprod
  norm_num at hs ⊢
  linarith only [hs,group_sum (i:=i) ht]

theorem amp_early (spec : Spec d j p f) (hi : j ≤ i) (ht : t+9 ≤ d) :
    ∏ k ∈ Ico i t, (p.rule k).amp = 1 := by
  apply prod_eq_one
  intro k hk
  obtain ⟨hl,hh⟩ := mem_Ico.mp hk
  apply Rule.amp_zero
  rw [spec.sl _ (mem_Ico.mpr ⟨by omega,by omega⟩)]
  unfold slack
  split_ifs <;> first | rfl | omega

theorem scale_eq (p : Plan n) (i t : ℕ) :
    scale p i (t-i) = ((2:ℝ)^(t-i) * ∏ k ∈ Ico i t, (p.rule k).amp) /
      ((n-i).choose (t-i) : ℝ) := by
  rw [scale,prod_mul_distrib,prod_const,card_range,prod_Ico_eq_prod_range]

end
end TreeAudit.CompactLongAmp

import TreeAudit.LongPrefix
import TreeAudit.Pay

/-! A scalar certificate for Route.Control, valid for an arbitrary target.
The endpoint coefficient depends only on the current level. -/
namespace TreeAudit.LongControl
open Finset TreeAudit.Route TreeAudit.Branch TreeAudit.Assemble
open TreeAudit.PrefixBridge (Reachable)
open scoped Classical
noncomputable section
variable {n i t k : ℕ}

theorem rational_power {z : ℝ} (hz : 0 ≤ z) (k : ℕ) (hk : (k:ℝ)*z < 2) :
    (1+z)^k * (2-k*z) ≤ 2+k*z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add_one] at hk ⊢
    have hk' : (k:ℝ)*z < 2 := by linarith
    have h := ih hk'
    have h1 : 0 ≤ (1+z)*(2-((k:ℝ)+1)*z) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hk.le)
    have h2 : 0 ≤ (k:ℝ)*((k:ℝ)+1)*z^3 := by positivity
    rw [pow_succ]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hk')
    linarith only [mul_le_mul_of_nonneg_right h h1, h2,sq_nonneg z]

theorem psi_bounded (hk : 0 < k) {x y m : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hm : 0 ≤ m) (h : 1/y=1/x-m/2) :
    psi k x m ≤ y := by
  have key : y*(2-m*x)=2*x := by
    field_simp at h
    linarith only [h]
  have pos : 0 < 2-m*x := pos_of_mul_pos_right
    (key.symm ▸ (show 0 < 2*x by positivity)) hy.le
  rcases hm.eq_or_lt with z|p
  · rw [← z,psi_zero k hk]
    rw [← z] at key
    linarith only [key]
  have k0 : (0:ℝ)<k := by exact_mod_cast hk
  have e : (k:ℝ)*(m*x/k) = m*x := mul_div_cancel₀ _ k0.ne'
  have bound := rational_power (z:=m*x/k) (by positivity) k (by rw [e];linarith)
  rw [e] at bound
  apply le_of_mul_le_mul_left _ p
  rw [mul_psi]
  apply le_of_mul_le_mul_right _ pos
  rw [mul_assoc m y,key]
  linarith only [bound]

def den (m : ℕ → ℝ) (t : ℕ) (U : ℝ) (i : ℕ) : ℝ :=
  1/U - (∑ j ∈ Ico i t, m j)/2

def coeff (m : ℕ → ℝ) (t : ℕ) (U : ℝ) (i : ℕ) : ℝ :=
  1/den m t U i

variable {p : Plan n} {f : Fees p} {b : Tag n}
    {h : Cube n → ℝ} {F : Family n} {m : ℕ → ℝ}
    {U : ℝ}

theorem den_mono {a : ℕ} (hnn : ∀ i, a ≤ i → i < t → 0 ≤ m i)
    (hi : a ≤ i) : den m t U a ≤ den m t U i := by
  have h : ∑ j ∈ Ico i t, m j ≤ ∑ j ∈ Ico a t, m j :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hi le_rfl)
      (fun _ h _ => hnn _ (mem_Ico.mp h).1 (mem_Ico.mp h).2)
  unfold den
  linarith

theorem coeff_step {a : ℕ} (hnn : ∀ i, a ≤ i → i < t → 0 ≤ m i)
    (hp : 0 < den m t U a) (hi : a ≤ i) (hit : i < t) (hk : 0 < k) :
    psi k (coeff m t U (i+1)) (m i) ≤ coeff m t U i := by
  have h0 := hp.trans_le (den_mono hnn hi)
  have h1 := hp.trans_le (den_mono hnn (hi.trans (Nat.le_succ _)))
  unfold coeff
  apply psi_bounded hk (by positivity) (by positivity) (hnn _ hi hit)
  rw [one_div,one_div,one_div,one_div,inv_inv,inv_inv]
  unfold den
  rw [← sum_Ico_sub_bot _ hit]
  ring

def Dominates (p : Plan n) (h : Cube n → ℝ) (F : Family n) (b : Tag n) (m : ℕ → ℝ) : Prop :=
  ∀ i, p.start < i → i < b.due → ∀ A, A.card=i → Reachable F A →
    ∀ X ∈ b.ends A, (nBound b i A:ℝ)*path p h b A X ≤ m i

def control (hb : b ∈ targets p)
    (pos : ∀ X, X.card ≤ p.stop → 0 < h X)
    (hnn : ∀ i, p.start ≤ i → i < b.due → 0 ≤ m i)
    (hp : 0 < den m b.due (f.U b) p.start)
    (hd : Dominates p h F b m) : Control p f h F b where
  W i _ _ := coeff m b.due (f.U b) i
  x i _ _ := coeff m b.due (f.U b) (i+1)
  terminal := by intro A _;simp [coeff,den]
  pos := by
    intro i hi _ A _ _ X _
    have := hp.trans_le (den_mono hnn (hi.trans (Nat.le_succ _)))
    unfold coeff;positivity
  average := by
    intro i _ _ A ha _ X hx
    obtain ⟨eq,sub,_⟩ := Tag.mem_ends.mp hx
    rw [sum_const,nsmul_eq_mul,card_sdiff sub,eq,ha]
  update := by
    intro i hi ht A ha hr X hx
    have hk : 0 < kBound b i A := by unfold kBound Tag.childrenLimit;split <;> omega
    have h0 := hp.trans_le (den_mono hnn (hi.le.trans (Nat.le_succ _)))
    have hp' := path_nonneg hb pos hx
    apply le_trans _ (coeff_step hnn hp hi.le ht hk)
    exact psi_mono _ (by unfold coeff;positivity)
      (mul_nonneg (by positivity) hp') le_rfl (hd i hi ht A ha hr X hx)

end
end TreeAudit.LongControl

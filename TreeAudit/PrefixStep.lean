import TreeAudit.PrefixBridge

/-! A11 for the exact set of first steps leading to a fixed terminal label.
The adjustment r is allowed to be increased to 1, producing a constant bound. -/
noncomputable section
open Finset
open scoped Classical
namespace TreeAudit.PrefixBridge
open TreeAudit.Prefix TreeAudit.Assemble TreeAudit.Branch

variable {n j h ell v : ℕ} {B : Family n} {D : ℕ → ℝ}
  {δ M bound H₀ : ℝ} {A F C : Cube n}

def lowerAt (r lo hi : ℝ) := if r < 1 then lo else hi
def upperAt (r lo hi : ℝ) := if r < 1 then mix r lo hi else hi

theorem mix_ends (r lo hi t : ℝ) :
    (if r < 1 then mix (r*t) lo hi else hi) =
      mix t (lowerAt r lo hi) (upperAt r lo hi) := by
  unfold lowerAt upperAt mix
  split <;> ring

theorem mix_le {t lo hi a b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : lo ≤ a) (hb : hi ≤ b) :
    mix t lo hi ≤ mix t a b :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hb ht)

theorem reach_child (hr : Reachable B A) (y : Fin n) : Reachable B (insert y A) := by
  obtain ⟨P,hp,hPA⟩ := hr
  exact ⟨P,hp,Subset.trans hPA (subset_insert _ _)⟩

/-- The outer case (also the only case for a single-column target).
    F is a fixed terminal label; there are v equally weighted first steps. -/
theorem outer_sum (good : Good n j h ell δ M bound B H₀)
    (hd : 0 < δ) (hm : 0 < M) (d : Admissible n j h δ M bound D)
    (hr : Reachable B A) (hAF : A ⊆ F) (hF : F.card ≤ h) (hh : h ≤ n)
    (hv : F.card - A.card = v) (vp : 0 < v)
    {r a₀ a₁ x₀ x₁ : ℝ} (ha : a₀ ≤ a₁)
    (hrho : rho n h j A.card v D ≤ r)
    (hx₀ : lowerAt r a₀ a₁ ≤ x₀) (hx₁ : upperAt r a₀ a₁ ≤ x₁) :
    ∑ y ∈ F \ A, mix (u B h ell δ M D (insert y A)) a₀ a₁ ≤
      (v:ℝ) * mix (u B h ell δ M D A) x₀ x₁ := by
  have hA : A.card < h := by omega
  have hc : (F \ A).card = v := (card_sdiff hAF).trans hv
  have hne : (F \ A).Nonempty := card_pos.mp (by omega)
  obtain ⟨hl,hu⟩ := u_bounds good hd hm d hr hA.le
  have hsum := mix_bound good hd hm d hr hA hh (F \ A) disjoint_sdiff hne ha
    (r:=r) (by rwa [hc])
  rw [hc,mix_ends] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left (mix_le hl hu hx₀ hx₁) (by positivity))

/-- The inner case. Exactly one next choice leaves the center C. Its
    contribution is bounded by a₁; there is no ρ hypothesis at v=1. -/
theorem inner_sum (good : Good n j h ell δ M bound B H₀)
    (hd : 0 < δ) (hm : 0 < M) (d : Admissible n j h δ M bound D)
    (hr : Reachable B A) (hAF : A ⊆ F) (hF : F.card ≤ h) (hh : h ≤ n)
    (hv : F.card - A.card = v) (vp : 0 < v) (hAC : A ⊆ C) (hFC : (F \ C).card = 1)
    {r a₀ a₁ b₀ b₁ x₀ x₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hrho : 1 < v → rho n h j A.card (v-1) D ≤ r)
    (hx₀ : a₁ + ((v-1:ℕ):ℝ) * lowerAt r b₀ b₁ ≤ (v:ℝ)*x₀)
    (hx₁ : a₁ + ((v-1:ℕ):ℝ) * upperAt r b₀ b₁ ≤ (v:ℝ)*x₁) :
    ∑ y ∈ F \ A, (if y ∈ C then mix (u B h ell δ M D (insert y A)) b₀ b₁
       else mix (u B h ell δ M D (insert y A)) a₀ a₁) ≤
      (v:ℝ) * mix (u B h ell δ M D A) x₀ x₁ := by
  let R := (F \ A).filter (fun y => y ∈ C)
  let S := (F \ A).filter (fun y => y ∉ C)
  have hA : A.card < h := by omega
  have hSc : S.card = 1 := by
    have heq : S = F \ C := by
      ext y
      simp only [S,mem_filter,mem_sdiff]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,fun z => t.2 (hAC z)⟩,t.2⟩⟩
    rw [heq,hFC]
  have hRc : R.card = v-1 := by
    have add : R.card + S.card = (F \ A).card :=
      by simpa only [sum_const,smul_eq_mul,mul_one] using sum_filter_add_sum_filter_not (F \ A) (fun y => y ∈ C) (fun _ => (1:ℕ))
    rw [card_sdiff hAF,hv] at add
    omega
  have hdis : Disjoint A R := Disjoint.mono_right (filter_subset _ _) disjoint_sdiff
  have hs : ∑ y ∈ S, mix (u B h ell δ M D (insert y A)) a₀ a₁ ≤ a₁ := by
    have point (y) (hy : y ∈ S) : mix (u B h ell δ M D (insert y A)) a₀ a₁ ≤ a₁ := by
      have hnt : y ∉ A := (mem_sdiff.mp (mem_filter.mp hy).1).2
      have hc : (insert y A).card ≤ h := by rw [card_insert_of_not_mem hnt];omega
      obtain ⟨h0,h1⟩ := u_bounds good hd hm d (reach_child hr y) hc
      apply (mix_le h0 h1 ha (le_refl a₁)).trans
      exact le_of_eq (by unfold mix;ring)
    simpa only [sum_const,nsmul_eq_mul,hSc,Nat.cast_one,one_mul] using sum_le_sum point
  have hi : ∑ y ∈ R, mix (u B h ell δ M D (insert y A)) b₀ b₁ ≤
      ((v-1:ℕ):ℝ)*mix (u B h ell δ M D A) (lowerAt r b₀ b₁) (upperAt r b₀ b₁) := by
    by_cases h1 : 1 < v
    · have hne : R.Nonempty := card_pos.mp (by omega)
      have hsum := mix_bound good hd hm d hr hA hh R hdis hne hb
        (r:=r) (by rw [hRc];exact hrho h1)
      rwa [hRc,mix_ends] at hsum
    · have hzero : R = ∅ := card_eq_zero.mp (by omega)
      rw [hzero,sum_empty,show v-1=0 by omega,Nat.cast_zero,zero_mul]
  rw [sum_ite]
  apply (add_le_add hi hs).trans
  obtain ⟨hu0,hu1⟩ := u_bounds good hd hm d hr hA.le
  have hmid := mix_le hu0 hu1 hx₀ hx₁
  unfold mix at hmid ⊢
  linarith only [hmid]

/-- The initial bound M/H₀ ≤ Mδ + bound. -/
theorem R0_bound (good : Good n j h ell δ M bound B H₀) (hm : 0 < M) :
    M/H₀ ≤ M*δ + bound := by
  rw [div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left good.inverse hm.le).trans
  rw [mul_add,mul_div_cancel₀ _ hm.ne']

/-- Bound (1-z_E) in A13 before any multiplication by a moment parameter. -/
theorem pay_ratio (good : Good n j h ell δ M bound B H₀)
    (hd : 0 < δ) (hm : 0 < M) (hh : h ≤ n) {E : Cube n} (he : E.card ≤ h) :
    (∑ A ∈ B.filter (fun A => A ⊆ E), H B h ell δ M E / H B h ell δ M A) ≤
      M/H₀ * (1 - δ * H B h ell δ M E) := by
  have hpay : ((B.filter (fun A => A ⊆ E)).card:ℝ)*H B h ell δ M E ≤
      M*(1-δ*H B h ell δ M E) := Swap.smooth_pay B ell hd hm he hh
  calc
    _ = ∑ _A ∈ B.filter (fun A => A ⊆ E), H B h ell δ M E / H₀ := by
      apply sum_congr rfl
      intro A hA
      have heq : H B h ell δ M A = H₀ := good.uniform A (mem_filter.mp hA).1
      rw [heq]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hpay good.positive.le

/-- For one E (endpoint or column) whose lower bin edge is z and whose
    coefficient is K. Upper parameters R₀ and P may be rounded upwards. -/
theorem initial_charge (good : Good n j h ell δ M bound B H₀)
    (hd : 0 < δ) (hm : 0 < M) (hh : h ≤ n) {E : Cube n} (he : E.card ≤ h)
    {z K R₀ P : ℝ} (hz : z ≤ δ*H B h ell δ M E) (hk : 0 ≤ K)
    (hr : M*δ + bound ≤ R₀) (hP : (1-z)*K ≤ P) :
    (∑ A ∈ B.filter (fun A => A ⊆ E), H B h ell δ M E / H B h ell δ M A * K) ≤
      R₀ * P := by
  have hr0 := (R0_bound good hm).trans hr
  have hmp : 0 < M/H₀ := div_pos hm good.positive
  have hp : 0 ≤ 1 - δ * H B h ell δ M E := by
    have hpe : ((B.filter (fun A => A ⊆ E)).card:ℝ)*H B h ell δ M E ≤
        M*(1-δ*H B h ell δ M E) := Swap.smooth_pay B ell hd hm he hh
    exact nonneg_of_mul_nonneg_right
      ((mul_nonneg (Nat.cast_nonneg _) (H_pos B ell hd hm he hh).le).trans hpe) hm
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (pay_ratio good hd hm hh he) hk).trans
  rw [mul_assoc]
  exact mul_le_mul hr0 ((mul_le_mul_of_nonneg_right (sub_le_sub_left hz 1) hk).trans hP)
    (mul_nonneg hp hk) (hmp.le.trans hr0)

end TreeAudit.PrefixBridge

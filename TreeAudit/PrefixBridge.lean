import TreeAudit.PrefixRandom
import TreeAudit.Branch

/-! A11-A12 for the finite prefix kernel. D is indexed by the absolute
    layer i (D i corresponds to D_{i-j} in the paper). All rounding choices
    are made once, in both the normalized coordinate and the ratio. -/
noncomputable section
open Finset
open scoped Classical
namespace TreeAudit.PrefixBridge
open TreeAudit.Prefix TreeAudit.Swap TreeAudit.Assemble
variable {n j h ell : ℕ}

def H (B : Family n) (h ell : ℕ) (δ M : ℝ) (A : Cube n) : ℝ :=
  Swap.cond h A (Swap.smoothed B ell δ M)

def eta (B : Family n) (h ell : ℕ) (δ M : ℝ) (A : Cube n) : ℝ :=
  hatMean B A h ell M / δ

def u (B : Family n) (h ell : ℕ) (δ M : ℝ) (D : ℕ → ℝ) (A : Cube n) : ℝ :=
  eta B h ell δ M A / D A.card

def ceiling (n j h : ℕ) (δ M bound : ℝ) (i : ℕ) : ℝ :=
  min ((2:ℝ)^j/M)
      ((1+Forced.xi (n-j) (h-j) (i-j))/2*(bound/M)) / δ

structure Admissible (n j h : ℕ) (δ M bound : ℝ) (D : ℕ → ℝ) : Prop where
  pos : ∀ i, j ≤ i → i ≤ h → 0 < D i
  upper : ∀ i, j ≤ i → i ≤ h → ceiling n j h δ M bound i ≤ D i

def Reachable (B : Family n) (A : Cube n) : Prop := ∃ P ∈ B, P ⊆ A

variable {B : Family n} {D : ℕ → ℝ} {δ M bound H₀ : ℝ} {A : Cube n}

theorem Admissible.enlarge {D' : ℕ → ℝ} (c : Admissible n j h δ M bound D)
    (hed : ∀ i, j ≤ i → i ≤ h → D i ≤ D' i) :
    Admissible n j h δ M bound D' :=
  ⟨fun i x y => (c.pos i x y).trans_le (hed i x y),
   fun i x y => (c.upper i x y).trans (hed i x y)⟩

theorem Reachable.rank (good : Good n j h ell δ M bound B H₀)
    (hr : Reachable B A) : j ≤ A.card := by
  obtain ⟨P,hP,hPA⟩ := hr
  exact (realized_info good.realized).1 P hP ▸ card_le_card hPA

theorem eta_nonneg (B : Family n) (A : Cube n) (h ell : ℕ)
    (hd : 0 < δ) (hm : 0 < M) : 0 ≤ eta B h ell δ M A :=
  div_nonneg (hatMean_nonneg _ _ _ _ hm) hd.le

theorem eta_bound (good : Good n j h ell δ M bound B H₀)
    (hd : 0 < δ) (hr : Reachable B A) (ha : A.card ≤ h) :
    eta B h ell δ M A ≤ ceiling n j h δ M bound A.card := by
  obtain ⟨P,hP,hPA⟩ := hr
  have hp := (realized_info good.realized).1 P hP
  have hw : j ≤ A.card := hp ▸ card_le_card hPA
  have hb := good.forced P hP (A \ P) disjoint_sdiff
    (by rw [card_sdiff hPA,hp];omega)
  rw [union_sdiff_of_subset hPA,card_sdiff hPA,hp] at hb
  exact div_le_div_of_nonneg_right hb hd.le

theorem u_bounds (good : Good n j h ell δ M bound B H₀) (hd : 0 < δ) (hm : 0 < M)
    (d : Admissible n j h δ M bound D)
    (hr : Reachable B A) (ha : A.card ≤ h) :
    0 ≤ u B h ell δ M D A ∧ u B h ell δ M D A ≤ 1 := by
  have hj := hr.rank good
  have hp := d.pos _ hj ha
  exact ⟨div_nonneg (eta_nonneg _ _ _ _ hd hm) hp.le,
    (div_le_one hp).mpr ((eta_bound good hd hr ha).trans (d.upper _ hj ha))⟩

theorem H_pos (B : Family n) (ell : ℕ) (hd : 0 < δ) (hm : 0 < M)
    (ha : A.card ≤ h) (hh : h ≤ n) :
    0 < H B h ell δ M A := cond_pos (smooth_pos B ell hd hm) ha hh

theorem ratio_bound (good : Good n j h ell δ M bound B H₀) (hd : 0 < δ) (hm : 0 < M)
    (d : Admissible n j h δ M bound D) (hr : Reachable B A)
    (ha : A.card ≤ h) (hh : h ≤ n) {E : Cube n} (he : E.card ≤ h)
    {z : ℝ} (hz : δ * H B h ell δ M E ≤ z) :
    H B h ell δ M E / H B h ell δ M A ≤
      z * (1 + D A.card * u B h ell δ M D A) := by
  have hp : 0 < δ + hatMean B A h ell M :=
    add_pos_of_pos_of_nonneg hd (hatMean_nonneg _ _ _ _ hm)
  have hinv : (H B h ell δ M A)⁻¹ ≤ δ + hatMean B A h ell M :=
    cond_inverse (smooth_pos B ell hd hm) hp ha hh (sum_smoothed _ _ _ _ ha hh).le
  have heq : D A.card * u B h ell δ M D A = hatMean B A h ell M / δ :=
    mul_div_cancel₀ _ (d.pos _ (hr.rank good) ha).ne'
  rw [heq,div_eq_mul_inv]
  apply (mul_le_mul_of_nonneg_left hinv (H_pos B ell hd hm he hh).le).trans
  calc
    _ = δ*H B h ell δ M E * (1 + hatMean B A h ell M / δ) := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hz
      (add_nonneg zero_le_one (div_nonneg (hatMean_nonneg _ _ _ _ hm) hd.le))

/-- The exceptional coordinates of one prefix are exactly its intersection
    with the candidate set of next choices. -/
theorem one_path (P R : Cube n) (ell : ℕ) (ha : A.card < h)
    (hh : h ≤ n) (hR : Disjoint A R) (y : Fin n) (hy : y ∈ R) :
    Mixture.weight (insert y A) id h ell P ≤ Mixture.weight A id h ell P +
      if y ∈ R ∩ P then ((n-h:ℕ):ℝ)/((h-A.card:ℕ):ℝ)*Mixture.weight A id h ell P else 0 := by
  have hya : y ∉ A := fun v => disjoint_left.mp hR v hy
  by_cases hP : y ∈ P
  · rw [if_pos (mem_inter.mpr ⟨hy,hP⟩)]
    have hsub := Forced.force_subset (A:=A) (E:={y}) id P ell
      (by rw [card_singleton];omega) hh (by simpa using hya)
    have hsingle : A ∪ ({y} : Cube n) = insert y A := by ext; simp [or_comm]
    rw [hsingle,card_singleton, Forced.xi, Nat.choose_one_right, Nat.choose_one_right] at hsub
    have hc : ((n-A.card:ℕ):ℝ) = ((h-A.card:ℕ):ℝ) + ((n-h:ℕ):ℝ) := by
      exact_mod_cast (show n-A.card = h-A.card+(n-h) by omega)
    have hp : 0 < ((h-A.card:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ha)
    apply hsub.trans
    rw [hc,add_div,div_self hp.ne']
    exact le_of_eq (by ring)
  · rw [if_neg (fun hv => hP (mem_inter.mp hv).2),add_zero]
    exact Forced.force_irrelevant id P ell ha hh hya hP

/-- Equation (9) without dividing by the number of choices. -/
theorem eta_sum (good : Good n j h ell δ M bound B H₀)
    (hd : 0 < δ) (hm : 0 < M) (ha : A.card < h) (hh : h ≤ n)
    (R : Cube n) (hR : Disjoint A R) :
    ∑ y ∈ R, eta B h ell δ M (insert y A) ≤
      ((R.card:ℝ)+ (min j R.card:ℕ) * (((n-h:ℕ):ℝ)/((h-A.card:ℕ):ℝ))) *
        eta B h ell δ M A := by
  let w : Cube n → ℝ := Mixture.weight A id h ell
  let w' (y : Fin n) : Cube n → ℝ := Mixture.weight (insert y A) id h ell
  have hw : ∀ P ∈ B, 0 ≤ w P :=
    fun _ _ => div_nonneg (sum_nonneg (fun _ _ => (coeff_pos _ _).le)) (by positivity)
  have hi (P : Cube n) (hp : P ∈ B) : R ∩ P ⊆ R ∧ (R ∩ P).card ≤ j := by
    refine ⟨inter_subset_left,?_⟩
    rw [← (realized_info good.realized).1 _ hp]
    exact card_le_card inter_subset_right
  have H := Branch.conditional_sum R B (fun P => R ∩ P) w w'
    (((n-h:ℕ):ℝ)/((h-A.card:ℕ):ℝ)) j (by positivity) hw hi
    (fun y hy P _ => one_path P R ell ha hh hR y hy)
  simp only [eta,hatMean,div_eq_mul_inv,← sum_mul]
  apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right H (inv_pos.mpr hm).le) (inv_pos.mpr hd).le).trans
  simp only [w,div_eq_mul_inv,mul_assoc,le_refl]

def growth (n h j i r : ℕ) : ℝ :=
  1 + ((min j r:ℕ):ℝ) * (((n-h:ℕ):ℝ)/((h-i:ℕ):ℝ)) / r

def scale (n h j i r : ℕ) (D : ℕ → ℝ) : ℝ :=
  D i / D (i+1) * growth n h j i r

def rho (n h j i r : ℕ) (D : ℕ → ℝ) : ℝ :=
  min 1 (scale n h j i r D)

theorem u_sum (good : Good n j h ell δ M bound B H₀)
    (hd : 0 < δ) (hm : 0 < M) (d : Admissible n j h δ M bound D)
    (hr : Reachable B A) (ha : A.card < h) (hh : h ≤ n)
    (R : Cube n) (hR : Disjoint A R) (hne : R.Nonempty) :
    ∑ y ∈ R, u B h ell δ M D (insert y A) ≤
      (R.card:ℝ) * (scale n h j A.card R.card D * u B h ell δ M D A) := by
  have hp : 0 < D A.card := d.pos _ (hr.rank good) ha.le
  have hp' : 0 < D (A.card+1) := d.pos _ (by have := hr.rank good;omega) ha
  have hcount : 0 < (R.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  calc
    _ = (∑ y ∈ R, eta B h ell δ M (insert y A)) / D (A.card+1) := by
      simp only [u,div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro y hy
      rw [card_insert_of_not_mem (fun v => disjoint_left.mp hR v hy)]
    _ ≤ _ := by
      apply (div_le_div_of_nonneg_right (eta_sum good hd hm ha hh R hR) hp'.le).trans
      apply le_of_eq
      unfold scale growth u
      generalize (((n-h:ℕ):ℝ)/((h-A.card:ℕ):ℝ)) = c
      field_simp
      ring

theorem mix_bound (good : Good n j h ell δ M bound B H₀)
    (hd : 0 < δ) (hm : 0 < M) (d : Admissible n j h δ M bound D)
    (hr : Reachable B A) (ha : A.card < h) (hh : h ≤ n)
    (R : Cube n) (hR : Disjoint A R) (hne : R.Nonempty)
    {lo hi r : ℝ} (hlo : lo ≤ hi) (hrho : rho n h j A.card R.card D ≤ r) :
    ∑ y ∈ R, Branch.mix (u B h ell δ M D (insert y A)) lo hi ≤
      (R.card:ℝ) * (if r < 1 then Branch.mix (r * u B h ell δ M D A) lo hi else hi) := by
  have hc (y : Fin n) (hy : y ∈ R) : u B h ell δ M D (insert y A) ≤ 1 := by
    have hw : Reachable B (insert y A) := by
      obtain ⟨P,hp,hpa⟩ := hr
      exact ⟨P,hp,Subset.trans hpa (subset_insert _ _)⟩
    apply (u_bounds good hd hm d hw _).2
    rw [card_insert_of_not_mem (fun v => disjoint_left.mp hR v hy)]
    exact ha
  by_cases lt : r < 1
  · have hraw : scale n h j A.card R.card D ≤ r :=
      (min_le_iff.mp hrho).resolve_left (not_le.mpr lt)
    apply Branch.conditional_mix R _ hlo hc
    exact (u_sum good hd hm d hr ha hh R hR hne).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hraw (u_bounds good hd hm d hr ha.le).1) (by positivity))
  · rw [if_neg lt]
    have H (y : Fin n) (hy : y ∈ R) : Branch.mix (u B h ell δ M D (insert y A)) lo hi ≤ hi := by
      unfold Branch.mix
      nlinarith only [mul_nonneg (sub_nonneg.mpr (hc _ hy)) (sub_nonneg.mpr hlo)]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum H

/-- The direct single-step estimate C_i of A2. -/
def stepCap (n h ell i : ℕ) : ℝ :=
  ((n-i:ℕ):ℝ) / (((n-i:ℕ):ℝ) - (ell:ℝ)*((n-h:ℕ):ℝ)/(((n-h:ℕ):ℝ)+ell))

def productCap (n h ell i v : ℕ) : ℝ :=
  ∏ k ∈ range v, stepCap n h ell (i+k)

/-- The direct multistep estimate, including E=S for grouped columns. -/
theorem direct_aux (B : Family n) (ell : ℕ) (hd : 0 < δ) (hm : 0 < M) (hh : h < n)
    (v : ℕ) {E : Cube n} (hsub : A ⊆ E) (he : E.card ≤ h) (hv : E.card = A.card+v) :
    H B h ell δ M E / H B h ell δ M A ≤ productCap n h ell A.card v := by
  have hA : A.card ≤ h := (card_le_card hsub).trans he
  have ha := H_pos B ell hd hm hA hh.le
  induction v generalizing E with
  | zero =>
    have heq : A = E := eq_of_subset_of_card_le hsub (by omega)
    rw [← heq,div_self ha.ne']
    simp [productCap]
  | succ v ih =>
    have hpos : 0 < (E \ A).card := by rw [card_sdiff hsub];omega
    obtain ⟨y,hy⟩ := card_pos.mp hpos
    obtain ⟨hyE,hyA⟩ := mem_sdiff.mp hy
    have hc : (E.erase y).card = A.card+v := by rw [card_erase_of_mem hyE];omega
    have hlt : (E.erase y).card < h := by omega
    have hprev := ih (subset_erase.mpr ⟨hsub,hyA⟩) hlt.le hc
    have hY := H_pos B ell hd hm hlt.le hh.le
    have hE := H_pos B ell hd hm he hh.le
    have hstep : H B h ell δ M E / H B h ell δ M (E.erase y) ≤
        stepCap n h ell (A.card+v) := by
      have hs := smooth_transition B ell hd hm hlt hh (not_mem_erase y E)
      rw [insert_erase hyE,hc] at hs
      exact hs
    unfold productCap
    rw [prod_range_succ]
    calc
      _ = H B h ell δ M (E.erase y) / H B h ell δ M A *
          (H B h ell δ M E / H B h ell δ M (E.erase y)) := by field_simp; ring
      _ ≤ _ := mul_le_mul hprev hstep (div_nonneg hE.le hY.le) ((div_nonneg hY.le ha.le).trans hprev)

theorem direct (B : Family n) (ell : ℕ) (hd : 0 < δ) (hm : 0 < M)
    (hh : h < n) {E : Cube n} (hsub : A ⊆ E) (he : E.card ≤ h) :
    H B h ell δ M E / H B h ell δ M A ≤ productCap n h ell A.card (E.card-A.card) :=
  direct_aux B ell hd hm hh _ hsub he (Nat.add_sub_of_le (card_le_card hsub)).symm

/-- Choose one entire affine bound for a fixed endpoint and level.
    Both options are valid independently of the rounding of upper bounds. -/
theorem affine_bound (good : Good n j h ell δ M bound B H₀)
    (hd : 0 < δ) (hm : 0 < M) (d : Admissible n j h δ M bound D) (hr : Reachable B A)
    (hh : h < n) {E : Cube n} (hsub : A ⊆ E) (he : E.card ≤ h)
    {z p : ℝ} (hz : δ * H B h ell δ M E ≤ z)
    (hp : productCap n h ell A.card (E.card-A.card) ≤ p) :
    H B h ell δ M E / H B h ell δ M A ≤
      Branch.mix (u B h ell δ M D A)
        (if z*(1+D A.card) ≤ p then z else p) (min p (z*(1+D A.card))) := by
  by_cases test : z*(1+D A.card) ≤ p
  · rw [if_pos test,min_eq_right test]
    exact (ratio_bound good hd hm d hr ((card_le_card hsub).trans he) hh.le he hz).trans
      (le_of_eq (by unfold Branch.mix; ring))
  · rw [if_neg test,min_eq_left (le_of_not_ge test)]
    exact ((direct B ell hd hm hh hsub he).trans hp).trans
      (le_of_eq (by unfold Branch.mix; ring))

end TreeAudit.PrefixBridge

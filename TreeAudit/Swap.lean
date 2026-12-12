import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset
namespace TreeAudit.Swap

/-! Uniform conditional averages and an exact exchange identity for A2. -/
noncomputable section
variable {n h : ℕ} {A : Finset (Fin n)} {x : Fin n}

def supersets (h : ℕ) (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun T => A ⊆ T ∧ T.card = h

def without (h : ℕ) (A : Finset (Fin n)) (x : Fin n) :=
  (supersets h A).filter fun T => x ∉ T

def cond (h : ℕ) (A : Finset (Fin n)) (X : Finset (Fin n) → ℝ) :=
  (∑ T ∈ supersets h A, (X T)⁻¹) / (supersets h A).card

theorem mem_sup {T : Finset (Fin n)} :
    T ∈ supersets h A ↔ A ⊆ T ∧ T.card = h := by simp [supersets]

theorem mem_more {T : Finset (Fin n)} :
    T ∈ supersets h (insert x A) ↔ (A ⊆ T ∧ T.card = h) ∧ x ∈ T := by
  rw [mem_sup, insert_subset_iff]; tauto

theorem mem_without {T : Finset (Fin n)} :
    T ∈ without h A x ↔ (A ⊆ T ∧ T.card = h) ∧ x ∉ T := by
  rw [without,mem_filter,mem_sup]

theorem nonempty_sup (ha : A.card ≤ h) (hh : h ≤ n) :
    (supersets h A).Nonempty := by
  obtain ⟨T,hT,_,ht⟩ := exists_subsuperset_card_eq (subset_univ A) ha
    (by simpa using hh)
  exact ⟨T,mem_sup.mpr ⟨hT,ht⟩⟩

theorem partition (x : Fin n) (h : ℕ) (A : Finset (Fin n))
    (W : Finset (Fin n) → ℝ) :
    (∑ T ∈ supersets h A, W T) =
      (∑ T ∈ supersets h (insert x A), W T) + ∑ T ∈ without h A x, W T := by
  have m : supersets h (insert x A) =
      (supersets h A).filter (fun T => x ∈ T) := by
    ext T
    rw [mem_more,mem_filter,mem_sup]
  rw [m,without,sum_filter_add_sum_filter_not]

/-- Exchange the distinguished element x for a missing element y.
    Each set without x receives exactly h - |A| incoming edges. -/
theorem exchange (h : ℕ) (hx : x ∉ A) (W : Finset (Fin n) → ℝ) :
    (∑ T ∈ supersets h (insert x A), ∑ y ∈ Tᶜ, W (insert y (T.erase x))) =
      ((h-A.card : ℕ) : ℝ) * ∑ R ∈ without h A x, W R := by
  have step : (∑ R ∈ without h A x, ∑ _y ∈ R \ A, W R) =
      ((h-A.card : ℕ) : ℝ) * ∑ R ∈ without h A x, W R := by
    rw [mul_sum]
    refine sum_congr rfl (fun R hR => ?_)
    obtain ⟨⟨hAR,hRh⟩,_⟩ := mem_without.mp hR
    rw [sum_const, nsmul_eq_mul, card_sdiff hAR, hRh]
  rw [← step, sum_sigma', sum_sigma']
  refine sum_nbij' (fun t => ⟨insert t.2 (t.1.erase x),t.2⟩)
      (fun t => ⟨insert x (t.1.erase t.2),t.2⟩) ?_ ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨T,y⟩ ht
    obtain ⟨hT,hy⟩ := mem_sigma.mp ht
    change y ∈ Tᶜ at hy
    have hyt := mem_compl.mp hy
    obtain ⟨⟨hAT,hTh⟩,hxt⟩ := mem_more.mp hT
    change A ⊆ T at hAT
    change T.card = h at hTh
    change x ∈ T at hxt
    have hyx : x ≠ y := fun e => hyt (e ▸ hxt)
    have hye : y ∉ T.erase x := fun v => hyt (mem_of_mem_erase v)
    refine mem_sigma.mpr ⟨mem_without.mpr ⟨⟨?_,?_⟩,?_⟩,?_⟩
    · exact Subset.trans (subset_erase.mpr ⟨hAT,hx⟩) (subset_insert _ _)
    · change (insert y (T.erase x)).card = h
      have := card_pos.mpr (show T.Nonempty from ⟨x,hxt⟩)
      rw [card_insert_of_not_mem hye,card_erase_of_mem hxt]
      omega
    · exact fun hxy => (mem_insert.mp hxy).elim hyx (not_mem_erase _ _)
    · exact mem_sdiff.mpr ⟨mem_insert_self _ _, fun v => hyt (hAT v)⟩
  · rintro ⟨T,y⟩ ht
    obtain ⟨hT,hy⟩ := mem_sigma.mp ht
    obtain ⟨⟨hAT,hTh⟩,hxt⟩ := mem_without.mp hT
    obtain ⟨hyt,hya⟩ := mem_sdiff.mp hy
    change A ⊆ T at hAT
    change T.card = h at hTh
    change x ∉ T at hxt
    change y ∈ T at hyt
    have hyx : y ≠ x := fun e => hxt (e ▸ hyt)
    have hxe : x ∉ T.erase y := fun v => hxt (mem_of_mem_erase v)
    refine mem_sigma.mpr ⟨mem_more.mpr ⟨⟨?_,?_⟩, mem_insert_self _ _⟩,mem_compl.mpr ?_⟩
    · exact Subset.trans (subset_erase.mpr ⟨hAT,hya⟩) (subset_insert _ _)
    · change (insert x (T.erase y)).card = h
      have := card_pos.mpr (show T.Nonempty from ⟨y,hyt⟩)
      rw [card_insert_of_not_mem hxe,card_erase_of_mem hyt]
      omega
    · exact fun hxy => (mem_insert.mp hxy).elim hyx (not_mem_erase _ _)
  · rintro ⟨T,y⟩ ht
    obtain ⟨hT,hy⟩ := mem_sigma.mp ht
    have hxt : x ∈ T := (mem_more.mp hT).2
    have hyt : y ∉ T := mem_compl.mp hy
    have hye : y ∉ T.erase x := fun v => hyt (mem_of_mem_erase v)
    dsimp
    rw [erase_insert hye,insert_erase hxt]
  · rintro ⟨T,y⟩ ht
    obtain ⟨hT,hy⟩ := mem_sigma.mp ht
    have hxt : x ∉ T := (mem_without.mp hT).2
    have hyt : y ∈ T := (mem_sdiff.mp hy).1
    have hxe : x ∉ T.erase y := fun v => hxt (mem_of_mem_erase v)
    dsimp
    rw [erase_insert hxe,insert_erase hyt]

/-- Finite reciprocal Jensen from the supporting line at z. -/
theorem reciprocal_mean {ι : Type*} (S : Finset ι) (Y : ι → ℝ) {z : ℝ}
    (hz : 0 < z) (hp : ∀ i ∈ S, 0 < Y i) (havg : ∑ i ∈ S, Y i ≤ (S.card:ℝ)*z) :
    (S.card:ℝ)/z ≤ ∑ i ∈ S, (Y i)⁻¹ := by
  have point (i : ι) (hi : i ∈ S) : 2*z - Y i ≤ z^2*(Y i)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (hp i hi)]
    nlinarith only [sq_nonneg (z-Y i)]
  have a := sum_le_sum point
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at a
  apply (div_le_iff₀ hz).mpr
  apply le_of_mul_le_mul_right _ hz
  nlinarith only [a,havg]

/-- Lower bound on the sum of all outgoing inverse weights from one T. -/
theorem row_bound {L : ℝ} {X : Finset (Fin n) → ℝ} (hp : ∀ T, 0 < X T)
    (hm : Monotone X) (hl : 0 ≤ L) (T : Finset (Fin n)) (x : Fin n)
    (hsize : T.card = h) (hh : h < n)
    (hstep : ∑ y ∈ Tᶜ, (X (insert y T) - X T) ≤ L * X T) :
    (((n-h:ℕ):ℝ)^2 / ((n-h:ℕ)+L)) * (X T)⁻¹ ≤
      ∑ y ∈ Tᶜ, (X (insert y (T.erase x)))⁻¹ := by
  let q : ℝ := (n-h:ℕ)
  have hq : 0 < q := by unfold q; exact_mod_cast Nat.sub_pos_of_lt hh
  let z := (q+L)*X T/q
  have hx := hp T
  have hz : 0 < z := by unfold z; positivity
  have hc : (Tᶜ.card:ℝ) = q := by rw [card_compl,Fintype.card_fin,hsize]
  have havg : ∑ y ∈ Tᶜ, X (insert y T) ≤ (Tᶜ.card:ℝ)*z := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc] at hstep
    rw [hc]
    unfold z
    rw [mul_div_cancel₀ _ hq.ne']
    nlinarith
  have hmain := reciprocal_mean Tᶜ (fun y => X (insert y T)) hz
    (fun _ _ => hp _) havg
  have heq : (Tᶜ.card:ℝ)/z = q^2/(q+L)*(X T)⁻¹ := by
    rw [hc]
    unfold z
    have hsum : 0 < q+L := by positivity
    field_simp; ring
  rw [heq] at hmain
  refine hmain.trans (sum_le_sum (fun y _ => ?_))
  exact (inv_le_inv₀ (hp _) (hp _)).mpr (hm (insert_subset_insert y (erase_subset _ _)))

/-- Each member of P = supersets h (insert x A) has exactly n-h ways
    to swap x out. This identity fixes the normalizing constants. -/
theorem swap_counts (h : ℕ) (hx : x ∉ A) :
    ((n-h:ℕ):ℝ) * (supersets h (insert x A)).card =
      ((h-A.card:ℕ):ℝ) * (without h A x).card := by
  have H := exchange h hx (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at H
  rw [← H]
  have eqn : ∀ T ∈ supersets h (insert x A), ((Tᶜ.card:ℕ):ℝ) = ((n-h:ℕ):ℝ) := by
    intro T ht
    rw [card_compl, Fintype.card_fin, (mem_more.mp ht).1.2]
  rw [sum_congr rfl eqn, sum_const, nsmul_eq_mul, mul_comm]


theorem cond_pos {X : Finset (Fin n) → ℝ} (hp : ∀ T, 0 < X T)
    (ha : A.card ≤ h) (hh : h ≤ n) :
    0 < cond h A X := by
  have hne := nonempty_sup ha hh
  have hc : 0 < ((supersets h A).card:ℝ) := by exact_mod_cast card_pos.mpr hne
  exact div_pos (sum_pos (fun i _ => inv_pos.mpr (hp i)) hne) hc

private theorem normalize {P R p q c a L : ℝ}
    (hq : 0 < q) (hl : 0 ≤ L) (ha : 0 < a) (hc : 0 < c)
    (hcard : p*c = (p+q)*a) (hmain : q^2/(q+L)*P ≤ p*R) :
    (p+q-L*q/(q+L)) * (P/a) ≤ (p+q) * ((P+R)/c) := by
  have hpos : 0 < q+L := by positivity
  have heq : p+q-L*q/(q+L) = p+q^2/(q+L) := by field_simp; ring
  rw [heq, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ ha hc]
  calc
    _ ≤ p*(P+R)*c := mul_le_mul_of_nonneg_right (by nlinarith only [hmain]) hc.le
    _ = _ := by rw [show p*(P+R)*c = (p*c)*(P+R) by ring,hcard]; ring

/-- A2, directly for the two finite uniform averages H(insert x A) and H(A).
    The input X may be any positive monotone set function satisfying
    the stated aggregate increment bound at the selected rank. -/
theorem transition {L : ℝ} {X : Finset (Fin n) → ℝ} (hp : ∀ T, 0 < X T)
    (hm : Monotone X) (hl : 0 ≤ L) (ha : A.card < h) (hh : h < n) (hx : x ∉ A)
    (hstep : ∀ T : Finset (Fin n), T.card = h →
      ∑ y ∈ Tᶜ, (X (insert y T) - X T) ≤ L * X T) :
    cond h (insert x A) X / cond h A X ≤
      ((n-A.card:ℕ):ℝ) /
        (((n-A.card:ℕ):ℝ) - L*((n-h:ℕ):ℝ)/(((n-h:ℕ):ℝ)+L)) := by
  let p : ℝ := (h-A.card:ℕ)
  let q : ℝ := (n-h:ℕ)
  have pp : 0 < p := by unfold p; exact_mod_cast Nat.sub_pos_of_lt ha
  have pq : 0 < q := by unfold q; exact_mod_cast Nat.sub_pos_of_lt hh
  have pqL : 0 < q+L := by positivity
  have hden : 0 < p+q-L*q/(q+L) := by
    rw [show p+q-L*q/(q+L) = p+q^2/(q+L) by field_simp; ring]
    positivity
  have hsz : ((n-A.card:ℕ):ℝ) = p+q := by
    unfold p q
    exact_mod_cast (show n-A.card = h-A.card+(n-h) by omega)
  have hia : (insert x A).card ≤ h := by rw [card_insert_of_not_mem hx]; omega
  have hu : 0 < ((supersets h A).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup ha.le hh.le))
  have hv : 0 < ((supersets h (insert x A)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup hia hh.le))
  have hcnt : p * ((supersets h A).card : ℝ) =
      (p+q) * ((supersets h (insert x A)).card : ℝ) := by
    have gen := partition x h A (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at gen
    rw [gen,mul_add,add_mul]
    exact congrArg (_ + ·) (swap_counts h hx).symm
  have htot : q^2/(q+L) * (∑ T ∈ supersets h (insert x A), (X T)⁻¹) ≤
      p * ∑ R ∈ without h A x, (X R)⁻¹ := by
    have ex := exchange h hx (fun T => (X T)⁻¹)
    rw [show p = ((h-A.card:ℕ):ℝ) by rfl, ← ex, mul_sum]
    refine sum_le_sum (fun T ht => ?_)
    have teq := (mem_more.mp ht).1.2
    exact row_bound hp hm hl T x teq hh (hstep T teq)
  rw [hsz]
  apply (div_le_div_iff₀ (cond_pos hp ha.le hh.le) hden).mpr
  rw [mul_comm (cond h (insert x A) X)]
  unfold cond
  rw [partition x h A (fun T => (X T)⁻¹)]
  exact normalize pq hl hv hu hcnt htot

/-- A conditional counting identity, valid for arbitrary summands W. -/
theorem sum_more (h : ℕ) (A : Finset (Fin n)) (W : Finset (Fin n) → ℝ) :
    (∑ x ∈ Aᶜ, ∑ T ∈ supersets h (insert x A), W T) =
      ((h-A.card:ℕ):ℝ) * ∑ T ∈ supersets h A, W T := by
  have eq (x : Fin n) : supersets h (insert x A) =
      (supersets h A).filter (fun T => x ∈ T) := by
    ext T
    rw [mem_more,mem_filter,mem_sup]
  simp only [eq, sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl (fun T hT => ?_)
  have ht : Aᶜ.filter (fun x => x ∈ T) = T \ A := by
    ext x
    rw [mem_filter,mem_compl,mem_sdiff,and_comm]
  obtain ⟨has,hts⟩ := mem_sup.mp hT
  rw [← sum_filter, ht, sum_const, nsmul_eq_mul, card_sdiff has, hts]

/-- The unnormalized conditional expectations average back to H(A). -/
theorem sum_cond (X : Finset (Fin n) → ℝ) (ha : A.card < h) (hh : h < n) :
    ∑ x ∈ Aᶜ, cond h (insert x A) X = ((n-A.card:ℕ):ℝ)*cond h A X := by
  have hp : 0 < ((h-A.card:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt ha)
  have hw : 0 < ((n-A.card:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (ha.trans hh))
  have hc : 0 < ((supersets h A).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup ha.le hh.le))
  have eq (x : Fin n) (hx : x ∈ Aᶜ) :
      cond h (insert x A) X =
      (∑ T ∈ supersets h (insert x A), (X T)⁻¹) *
       (((n-A.card:ℕ):ℝ)/(((h-A.card:ℕ):ℝ)*(supersets h A).card)) := by
    have hcnt : ((h-A.card:ℕ):ℝ) * (supersets h A).card =
        ((n-A.card:ℕ):ℝ) * (supersets h (insert x A)).card := by
      have gen := partition x h A (fun _ => (1:ℝ))
      simp only [sum_const,nsmul_eq_mul,mul_one] at gen
      have hs : ((n-A.card:ℕ):ℝ) = ((h-A.card:ℕ):ℝ) + ((n-h:ℕ):ℝ) := by
        exact_mod_cast (show n-A.card = h-A.card+(n-h) by omega)
      rw [hs,gen,mul_add,add_mul]
      exact congrArg (_ + ·) (swap_counts h (mem_compl.mp hx)).symm
    rw [hcnt, ← div_div, div_self hw.ne']
    simp only [cond,one_div, div_eq_mul_inv, one_mul]
  rw [sum_congr rfl eq, ← sum_mul, sum_more h A (fun T => (X T)⁻¹)]
  unfold cond
  field_simp; ring

/-- The transition weights P in A2 sum to one on each row. -/
theorem row_sum {X : Finset (Fin n) → ℝ} (hp : ∀ T, 0 < X T)
    (ha : A.card < h) (hh : h < n) :
    ∑ x ∈ Aᶜ, cond h (insert x A) X / (((n-A.card : ℕ):ℝ)*cond h A X) = 1 := by
  have hw : 0 < ((n-A.card : ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (ha.trans hh))
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_cond X ha hh, mul_inv_cancel₀ (mul_pos hw (cond_pos hp ha.le hh.le)).ne']


/-- The actual reciprocal binomial coefficient in A1. -/
def coeff (L k : ℕ) : ℝ := ((L+k).choose k : ℝ)⁻¹

theorem coeff_pos (L k : ℕ) : 0 < coeff L k :=
  inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

theorem coeff_step (L k : ℕ) :
    ((k+1:ℕ):ℝ) * (coeff L k - coeff L (k+1)) = (L:ℝ) * coeff L (k+1) := by
  have h : ((L+k+1:ℕ):ℝ) * ((L+k).choose k : ℝ) =
      ((L+k+1).choose (k+1) : ℝ) * ((k+1:ℕ):ℝ) := by
    exact_mod_cast Nat.succ_mul_choose_eq (L+k) k
  have heq : (k+1:ℕ)*coeff L k = ((L+k+1:ℕ):ℝ)*coeff L (k+1) := by
    have h0 : 0 < ((L+k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1 : 0 < ((L+k+1).choose (k+1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    unfold coeff
    rw [← Nat.add_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h0.ne' h1.ne']
    exact (mul_comm _ _).trans h.symm
  rw [mul_sub,heq]
  push_cast
  ring

theorem coeff_mono (L : ℕ) : Antitone (coeff L) := by
  apply antitone_nat_of_succ_le
  intro k
  have h : 0 ≤ ((k+1:ℕ):ℝ)*(coeff L k - coeff L (k+1)) := by
    rw [coeff_step]
    exact mul_nonneg (Nat.cast_nonneg _) (coeff_pos _ _).le
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

def smoothed (B : Finset (Finset (Fin n))) (L : ℕ) (δ M : ℝ) (T : Finset (Fin n)) : ℝ :=
  δ + M⁻¹ * ∑ P ∈ B, coeff L (P \ T).card

variable (B : Finset (Finset (Fin n))) (L : ℕ) {δ M : ℝ}

theorem smooth_pos (hd : 0 < δ) (hm : 0 < M) (T : Finset (Fin n)) :
    0 < smoothed B L δ M T := by
  exact add_pos_of_pos_of_nonneg hd
    (mul_nonneg (inv_pos.mpr hm).le (sum_nonneg (fun P _ => (coeff_pos _ _).le)))

theorem smooth_mono (δ : ℝ) (hm : 0 < M) :
    Monotone (smoothed B L δ M) := by
  intro S T hst
  refine add_le_add_left (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (inv_pos.mpr hm).le) _
  exact fun P _ => coeff_mono L (card_le_card (sdiff_subset_sdiff (Subset.refl _) hst))

theorem one_prefix (P T : Finset (Fin n)) :
    ∑ y ∈ Tᶜ, (coeff L (P \ insert y T).card - coeff L (P \ T).card) ≤
      (L:ℝ)*coeff L (P \ T).card := by
  let k := (P \ T).card
  have h : ∀ y : Fin n, coeff L (P \ insert y T).card - coeff L (P \ T).card =
      if y ∈ P \ T then coeff L (k-1) - coeff L k else 0 := by
    intro y
    rw [sdiff_insert]
    split
    · rename_i hy
      rw [card_erase_of_mem hy]
    · rename_i hy
      rw [erase_eq_of_not_mem hy,sub_self]
  have hf : Tᶜ.filter (fun y => y ∈ P \ T) = P \ T := by
    ext y
    exact mem_filter.trans ⟨fun v => v.2,fun v => ⟨mem_compl.mpr (mem_sdiff.mp v).2,v⟩⟩
  simp only [h]
  rw [← sum_filter, hf, sum_const, nsmul_eq_mul]
  change (k:ℝ) * (coeff L (k-1)-coeff L k) ≤ (L:ℝ) * coeff L k
  generalize k = i
  cases i with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (coeff_pos _ _).le
  | succ i => exact (coeff_step L i).le

theorem smooth_step (hd : 0 < δ) (hm : 0 < M) (T : Finset (Fin n)) :
    ∑ y ∈ Tᶜ, (smoothed B L δ M (insert y T) - smoothed B L δ M T) ≤
      (L:ℝ) * smoothed B L δ M T := by
  unfold smoothed
  simp only [add_sub_add_left_eq_sub, ← mul_sub, ← sum_sub_distrib]
  rw [← mul_sum, sum_comm]
  have aux := sum_le_sum (s:=B) (fun P _ => one_prefix L P T)
  rw [← mul_sum] at aux
  apply (mul_le_mul_of_nonneg_left aux (inv_pos.mpr hm).le).trans
  nlinarith only [mul_nonneg (Nat.cast_nonneg L) hd.le]

/-- The desired one-step bound with no hypothesis left about X. -/
theorem smooth_transition (hd : 0 < δ) (hm : 0 < M) (ha : A.card < h) (hh : h < n)
    (hx : x ∉ A) :
    cond h (insert x A) (smoothed B L δ M) / cond h A (smoothed B L δ M) ≤
      ((n-A.card:ℕ):ℝ) /
        (((n-A.card:ℕ):ℝ) - (L:ℝ)*((n-h:ℕ):ℝ)/(((n-h:ℕ):ℝ)+L)) :=
  transition (smooth_pos B L hd hm) (smooth_mono B L δ hm) (Nat.cast_nonneg L)
    ha hh hx (fun T _ => smooth_step B L hd hm T)

/-- A1 bound used at the initial layer. The left factor is the number
    of initial labels contained in A, before normalization by M. -/
theorem smooth_pay (hd : 0 < δ) (hm : 0 < M) (ha : A.card ≤ h) (hh : h ≤ n) :
    ((B.filter (fun P => P ⊆ A)).card:ℝ) * cond h A (smoothed B L δ M) ≤
      M * (1 - δ * cond h A (smoothed B L δ M)) := by
  let c : ℝ := (B.filter (fun P => P ⊆ A)).card
  have point (T : Finset (Fin n)) (hT : T ∈ supersets h A) :
      (δ+M⁻¹*c) * (smoothed B L δ M T)⁻¹ ≤ 1 := by
    have hc : c ≤ ∑ P ∈ B, coeff L (P \ T).card := by
      calc
        _ = ∑ _P ∈ B.filter (fun P => P ⊆ A), (1:ℝ) := by
            rw [sum_const,nsmul_eq_mul,mul_one]
        _ = ∑ P ∈ B.filter (fun P => P ⊆ A), coeff L (P \ T).card := by
            refine sum_congr rfl (fun P hP => ?_)
            have hPT := Subset.trans (mem_filter.mp hP).2 (mem_sup.mp hT).1
            simp [sdiff_eq_empty_iff_subset.mpr hPT,coeff]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => (coeff_pos _ _).le)
    rw [← div_eq_mul_inv, div_le_iff₀ (smooth_pos B L hd hm T), one_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hc (inv_pos.mpr hm).le) _
  have hv : (δ+M⁻¹*c)*cond h A (smoothed B L δ M) ≤ 1 := by
    have hc : 0 < ((supersets h A).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup ha hh))
    unfold cond
    rw [← mul_div_assoc, div_le_iff₀ hc,one_mul,mul_sum]
    simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum point
  have hfact : M*(δ+M⁻¹*c) = M*δ+c := by
    rw [mul_add, ← mul_assoc M M⁻¹, mul_inv_cancel₀ hm.ne',one_mul]
  have hfinal := mul_le_mul_of_nonneg_left hv hm.le
  rw [← mul_assoc,hfact] at hfinal
  change c * _ ≤ _
  nlinarith only [hfinal]

/-- A2, reciprocal Jensen for every fixed initial label with the stated
    bound F on its conditional average of X. -/
theorem cond_inverse {X : Finset (Fin n) → ℝ} (hp : ∀ T, 0 < X T)
    {F : ℝ} (hf : 0 < F) (ha : A.card ≤ h) (hh : h ≤ n)
    (havg : ∑ T ∈ supersets h A, X T ≤ ((supersets h A).card:ℝ)*F) :
    (cond h A X)⁻¹ ≤ F := by
  have hc : 0 < ((supersets h A).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup ha hh))
  have hmean := reciprocal_mean (supersets h A) X hf (fun T _ => hp T) havg
  rw [← one_div, div_le_iff₀ (cond_pos hp ha hh)]
  unfold cond
  rw [← mul_div_assoc, le_div_iff₀ hc, one_mul, mul_comm F]
  exact (div_le_iff₀ hf).mp hmean

end
end TreeAudit.Swap

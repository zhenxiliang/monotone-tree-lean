import TreeAudit.Mixture
open Finset
open scoped Classical
namespace TreeAudit.Forced
open TreeAudit.Mixture TreeAudit.Swap
noncomputable section

/-- Ratio of unconstrained and constrained subset counts. -/
def xi (N H i : ℕ) : ℝ := (N.choose i:ℝ) / (H.choose i:ℝ)

theorem xi_nonneg (N H i : ℕ) : 0 ≤ xi N H i := by unfold xi; positivity

theorem xi_next {N H i : ℕ} (_hN : H ≤ N) (hi : i < H) :
    xi N H (i+1) = xi N H i * ((N-i:ℕ):ℝ) / ((H-i:ℕ):ℝ) := by
  have hn (K : ℕ) : (K.choose (i+1):ℝ) * ((i+1:ℕ):ℝ) =
      (K.choose i:ℝ)*((K-i:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq K i
  have hp : 0 < ((i+1:ℕ):ℝ) := by positivity
  have hh : 0 < (H.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi.le)
  have hr : 0 < ((H-i:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  unfold xi
  rw [← mul_div_mul_right (N.choose (i+1):ℝ) (H.choose (i+1):ℝ) hp.ne',
    hn N,hn H]
  field_simp

theorem xi_incr {N H i : ℕ} (hN : H ≤ N) (hi : i < H) :
    xi N H (i+1) - xi N H i = xi N H i * ((N-H:ℕ):ℝ) / ((H-i:ℕ):ℝ) := by
  have hr : 0 < ((H-i:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi)
  have hn : ((N-i:ℕ):ℝ) = ((N-H:ℕ):ℝ) + ((H-i:ℕ):ℝ) := by
    exact_mod_cast (show N-i = N-H+(H-i) by omega)
  rw [xi_next hN hi,hn]
  field_simp
  ring

theorem xi_mono {N H i k : ℕ} (hN : H ≤ N) (hi : i ≤ k) (hk : k ≤ H) :
    xi N H i ≤ xi N H k := by
  induction k,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply (ih (by omega)).trans
    apply sub_nonneg.mp
    rw [xi_incr hN (show j < H by omega)]
    exact div_nonneg (mul_nonneg (xi_nonneg _ _ _) (by positivity)) (by positivity)

theorem xi_one {N H k : ℕ} (hN : H ≤ N) (hk : k ≤ H) :
    1 ≤ xi N H k := by
  have h := xi_mono hN (Nat.zero_le k) hk
  simpa [xi] using h

theorem xi_rise {N H i k : ℕ} (hN : H ≤ N) (hi : i ≤ k) (hk : k < H) :
    xi N H (i+1) - xi N H i ≤ xi N H (k+1) - xi N H k := by
  rw [xi_incr hN (hi.trans_lt hk), xi_incr hN hk]
  apply div_le_div₀
  · exact mul_nonneg (xi_nonneg _ _ _) (Nat.cast_nonneg (N-H))
  · exact mul_le_mul_of_nonneg_right (xi_mono hN hi hk.le) (Nat.cast_nonneg (N-H))
  · exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  · exact_mod_cast Nat.sub_le_sub_left hi H

/-- The secant slope over an initial interval cannot exceed that over
    a longer initial interval. -/
theorem xi_chord {N H i k : ℕ} (hN : H ≤ N) (hi : i ≤ k) (hk : k ≤ H) (hp : 0 < k) :
    xi N H i ≤ 1 + (xi N H k - 1) * (i:ℝ)/(k:ℝ) := by
  have hp' : 0 < (k:ℝ) := by exact_mod_cast hp
  rw [← sub_le_iff_le_add',le_div_iff₀ hp']
  clear hp hp'
  induction k,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk' ih =>
      have hs : (xi N H i - 1) ≤ (i:ℝ)*(xi N H (k+1) - xi N H k) := by
        have point : ∀ j ∈ range i, xi N H (j+1) - xi N H j ≤
            xi N H (k+1) - xi N H k :=
          fun j hj => xi_rise hN ((mem_range.mp hj).le.trans hk') (by omega)
        have a := sum_le_sum point
        rw [sum_range_sub,sum_const,nsmul_eq_mul] at a
        simpa only [card_range,xi,Nat.choose_zero_right,Nat.cast_one,div_one] using a
      push_cast
      nlinarith only [hs,ih (by omega)]

variable {n h : ℕ} {A E : Finset (Fin n)} {G : Type*}

/-- The number of h-subsets extending the required set. -/
theorem supersets_card (ha : A.card ≤ h) :
    (supersets h A).card = (n-A.card).choose (h-A.card) := by
  have hd : ∀ t ∈ Aᶜ.powersetCard (h-A.card), Disjoint A t := by
    intro t ht
    exact disjoint_left.mpr (fun a ha hat =>
      (mem_compl.mp ((mem_powersetCard.mp ht).1 hat)) ha)
  have he : (Aᶜ.powersetCard (h-A.card)).card = (n-A.card).choose (h-A.card) := by
    rw [card_powersetCard,card_compl,Fintype.card_fin]
  rw [← he]
  refine card_nbij' (fun T => T \ A) (fun U => A ∪ U) ?_ ?_ ?_ ?_
  · intro T ht
    obtain ⟨hT,hc⟩ := mem_sup.mp ht
    exact mem_powersetCard.mpr ⟨fun a hh => mem_compl.mpr (mem_sdiff.mp hh).2,
      by rw [card_sdiff hT,hc]⟩
  · intro t ht
    exact mem_sup.mpr ⟨subset_union_left,by
      rw [card_union_of_disjoint (hd _ ht),(mem_powersetCard.mp ht).2]
      omega⟩
  · exact fun T ht => union_sdiff_of_subset (mem_sup.mp ht).1
  · exact fun t ht => union_sdiff_cancel_left (hd _ ht)

/-- Conditioning on b new coordinates costs at most the inverse probability
    of their joint inclusion. -/
theorem force_subset (X : G → Finset (Fin n)) (u : G) (ell : ℕ)
    (ha : A.card+E.card ≤ h) (hh : h ≤ n) (he : Disjoint A E) :
    weight (A ∪ E) X h ell u ≤ weight A X h ell u * xi (n-A.card) (h-A.card) E.card := by
  have hsub : supersets h (A ∪ E) ⊆ supersets h A := by
    intro T ht
    obtain ⟨h1,h2⟩ := mem_sup.mp ht
    exact mem_sup.mpr ⟨Subset.trans subset_union_left h1,h2⟩
  have hs : ∑ T ∈ supersets h (A ∪ E), coeff ell (X u \ T).card ≤
      ∑ T ∈ supersets h A, coeff ell (X u \ T).card :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (coeff_pos _ _).le)
  have hA : A.card ≤ h := by omega
  have hB : (A ∪ E).card ≤ h := by rw [card_union_of_disjoint he]; omega
  have hnum : 0 < ((supersets h A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup hA hh))
  have hden : 0 < ((supersets h (A ∪ E)).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup hB hh))
  have hbin : 0 < ((h-A.card).choose E.card:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcancel : ((supersets h A).card:ℝ) * ((h-A.card).choose E.card:ℝ) =
      ((n-A.card).choose E.card:ℝ) * (supersets h (A ∪ E)).card := by
    rw [supersets_card hA, supersets_card hB,card_union_of_disjoint he,← Nat.sub_sub,← Nat.sub_sub]
    exact_mod_cast Nat.choose_mul (Nat.sub_le_sub_right hh A.card)
      (show E.card ≤ h-A.card by omega)
  unfold weight
  apply (div_le_div_of_nonneg_right hs hden.le).trans
  apply le_of_eq
  generalize ∑ T ∈ supersets h A, coeff ell (X u \ T).card = y
  unfold xi
  rw [div_mul_div_comm, div_eq_div_iff hden.ne' (mul_pos hnum hbin).ne',hcancel,mul_assoc]

/-- Forcing an irrelevant coordinate displaces some other choice. -/
theorem force_irrelevant (X : G → Finset (Fin n)) (u : G) (ell : ℕ)
    (ha : A.card < h) (hh : h ≤ n) {x : Fin n} (hx : x ∉ A) (hxu : x ∉ X u) :
    weight (insert x A) X h ell u ≤ weight A X h ell u := by
  let W (T : Finset (Fin n)) := coeff ell (X u \ T).card
  let Y := supersets h (insert x A)
  let Z := without h A x
  let p : ℝ := (h-A.card:ℕ)
  let q : ℝ := (n-h:ℕ)
  have point (T : Finset (Fin n)) (ht : T ∈ Y) :
      q * W T ≤ ∑ y ∈ Tᶜ, W (insert y (T.erase x)) := by
    have he : q * W T = ∑ _y ∈ Tᶜ, W T := by
      rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,(mem_more.mp ht).1.2]
    rw [he]
    refine sum_le_sum (fun y hy => ?_)
    apply coeff_mono
    apply card_le_card
    intro z hz
    obtain ⟨hzX,hzN⟩ := mem_sdiff.mp hz
    have hzx : z ≠ x := fun eq => hxu (eq ▸ hzX)
    exact mem_sdiff.mpr ⟨hzX,fun hzT => hzN (mem_insert_of_mem (mem_erase.mpr ⟨hzx,hzT⟩))⟩
  have hswap : q * ∑ T ∈ Y, W T ≤ p * ∑ T ∈ Z, W T := by
    rw [mul_sum]
    exact (sum_le_sum point).trans (exchange h hx W).le
  have hcnt : q * Y.card = p * Z.card := swap_counts h hx
  have hp : 0 < p := by unfold p; exact_mod_cast Nat.sub_pos_of_lt ha
  have hnum : 0 < ((supersets h A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup ha.le hh))
  have hden : 0 < (Y.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr
    (nonempty_sup (by rw [card_insert_of_not_mem hx]; omega) hh))
  have hc : ((supersets h A).card:ℝ) = Y.card + (Z.card:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using partition x h A (fun _ => (1:ℝ))
  change (∑ T ∈ Y, W T) / (Y.card:ℝ) ≤ (∑ T ∈ supersets h A, W T) / (supersets h A).card
  rw [div_le_div_iff₀ hden hnum,hc,partition x h A W,mul_add,add_mul]
  apply add_le_add_left
  apply le_of_mul_le_mul_left _ hp
  have hcw := mul_le_mul_of_nonneg_left hswap hden.le
  change p * ((∑ T ∈ Y, W T)*Z.card) ≤ p * ((∑ T ∈ Z, W T)*Y.card)
  calc
    _ = p * Z.card * (∑ T ∈ Y, W T) := by ring
    _ = q * Y.card * (∑ T ∈ Y, W T) := by rw [hcnt]
    _ ≤ _ := by nlinarith only [hcw]

theorem force_irrelevant_set (X : G → Finset (Fin n)) (u : G) (ell : ℕ)
    (ha : A.card + E.card ≤ h) (hh : h ≤ n) (he : Disjoint A E) (hd : Disjoint (X u) E) :
    weight (A ∪ E) X h ell u ≤ weight A X h ell u := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [card_insert_of_not_mem hx] at ha
    obtain ⟨hxa,hAS⟩ := disjoint_insert_right.mp he
    obtain ⟨hxu,hUS⟩ := disjoint_insert_right.mp hd
    rw [union_insert]
    apply le_trans _ (ih (by omega) hAS hUS)
    exact force_irrelevant X u ell
      (by rw [card_union_of_disjoint hAS]; omega) hh (by simp [hx,hxa]) hxu

/-- First force the coordinates that occur in the current path label,
    then add the irrelevant coordinates. Use the secant bound for ξ. -/
theorem force_chord (X : G → Finset (Fin n)) (u : G) (ell : ℕ)
    (ha : A.card + E.card ≤ h) (hh : h ≤ n) (he : Disjoint A E) (hne : E.Nonempty) :
    weight (A ∪ E) X h ell u ≤ weight A X h ell u *
      (1 + (xi (n-A.card) (h-A.card) E.card - 1) *
        ((E.filter (fun i => i ∈ X u)).card:ℝ) / (E.card:ℝ)) := by
  let D := E.filter (fun i => i ∈ X u)
  have hD : D ⊆ E := filter_subset _ _
  have hle : D.card ≤ E.card := card_le_card hD
  have hAD : Disjoint A D := Disjoint.mono_right hD he
  have hAX : Disjoint (A ∪ D) (E \ D) :=
    disjoint_union_left.mpr ⟨Disjoint.mono_right sdiff_subset he,disjoint_sdiff⟩
  have hUX : Disjoint (X u) (E \ D) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨hE,hN⟩ := mem_sdiff.mp hy
    exact hN (mem_filter.mpr ⟨hE,hx⟩)
  have hsize : (A ∪ D).card + (E \ D).card ≤ h := by
    rw [card_union_of_disjoint hAD,card_sdiff hD]
    omega
  have h1 := force_irrelevant_set X u ell hsize hh hAX hUX
  rw [union_assoc,union_sdiff_of_subset hD] at h1
  apply h1.trans
  apply (force_subset X u ell (by omega) hh hAD).trans
  have hp : 0 ≤ weight A X h ell u :=
    div_nonneg (sum_nonneg (fun _ _ => (coeff_pos _ _).le)) (by positivity)
  exact mul_le_mul_of_nonneg_left (xi_chord (Nat.sub_le_sub_right hh _) hle
    (by omega) (card_pos.mpr hne)) hp

/-- A4 for the zero base label: all forced coordinates together cost at
    most the midpoint factor. No assumption on the individual path means
    or subgroup-weight representation remains. -/
theorem initial_mean [Fintype G] [AddGroup G] {I : Type*}
    {V : I → Type*} [∀ i, AddGroup (V i)] (L : ∀ i, G →+ V i)
    (S : Finset I) (code : ∀ i, V i → Fin n)
    (hi : ∀ i ∈ S, Function.Injective (code i))
    (hd : ∀ i ∈ S, ∀ j ∈ S, ∀ a b, code i a = code j b → i=j)
    (ell : ℕ) (hn : 0 < n) (hsize : 2*S.card ≤ n)
    (hA : A = label L S code 0)
    (ha : A.card + E.card ≤ h) (hh : h ≤ n) (he : Disjoint A E) :
    (∑ u, weight (A ∪ E) (label L S code) h ell u) ≤
      (1 + xi (n-A.card) (h-A.card) E.card)/2 *
        ∑ u, weight A (label L S code) h ell u := by
  by_cases hne : E.Nonempty
  · refine Half.midpoint E hne (fun i u => i ∈ label L S code u)
      (weight A (label L S code) h ell)
      (weight (A ∪ E) (label L S code) h ell)
      (xi (n-A.card) (h-A.card) E.card)
      (xi_one (Nat.sub_le_sub_right hh _) (by omega)) ?_ ?_
    · intro i hiS
      have hx : i ∉ A := fun h' => disjoint_left.mp he h' hiS
      rw [hA] at hx ⊢
      rw [filter_congr_decidable univ (fun u => i ∈ label L S code u)
        (fun u => Classical.propDecidable _)]
      exact coordinate_half L S code hi hd h ell hn hsize i hx
    · intro u
      rw [filter_congr_decidable E (fun i => i ∈ label L S code u)
        (fun i => Classical.propDecidable _)]
      exact force_chord (label L S code) u ell ha hh he hne
  · rw [not_nonempty_iff_eq_empty.mp hne]
    norm_num [xi]

/-- Translate each block and all input strings simultaneously. This removes
    the restriction to the zero input in initial_mean. -/
theorem any_initial_mean [Fintype G] [AddGroup G] {I : Type*}
    {V : I → Type*} [∀ i, AddGroup (V i)] (L : ∀ i, G →+ V i)
    (S : Finset I) (code : ∀ i, V i → Fin n)
    (hi : ∀ i ∈ S, Function.Injective (code i))
    (hd : ∀ i ∈ S, ∀ j ∈ S, ∀ a b, code i a = code j b → i=j)
    (ell : ℕ) (hn : 0 < n) (hsize : 2*S.card ≤ n)
    (v : G) (hA : A = label L S code v)
    (ha : A.card + E.card ≤ h) (hh : h ≤ n) (he : Disjoint A E) :
    (∑ u, weight (A ∪ E) (label L S code) h ell u) ≤
      (1 + xi (n-A.card) (h-A.card) E.card)/2 *
        ∑ u, weight A (label L S code) h ell u := by
  let tr : ∀ i, V i → Fin n := fun i a => code i (a + L i v)
  have ht (u : G) : label L S tr u = label L S code (u+v) := by
    simp [label,tr,map_add]
  have hin : ∀ i ∈ S, Function.Injective (tr i) :=
    fun i h _ _ eq => add_right_cancel (hi i h eq)
  have hdis : ∀ i ∈ S, ∀ j ∈ S, ∀ a b, tr i a = tr j b → i=j :=
    fun i h j hj a b eq => hd i h j hj _ _ eq
  have hzero : A = label L S tr 0 := by rw [ht,zero_add,hA]
  have hsum (R : Finset (Fin n)) :
      (∑ u, weight R (label L S tr) h ell u) =
      (∑ u, weight R (label L S code) h ell u) := by
    refine sum_nbij' (fun u => u+v) (fun u => u-v) (fun _ _ => mem_univ _)
      (fun _ _ => mem_univ _) (fun _ _ => add_sub_cancel_right _ _)
      (fun _ _ => sub_add_cancel _ _) ?_
    intro u _
    simp only [weight, ht]
  have main := initial_mean L S tr hin hdis ell hn hsize hzero ha hh he
  rwa [hsum,hsum] at main

end
end TreeAudit.Forced

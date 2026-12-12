import TreeAudit.Prefix
noncomputable section
open Finset
open scoped Classical
namespace TreeAudit.Prefix
open TreeAudit.Swap TreeAudit.Mixture
/-! A2. Exact hypergeometric means on uniform supersets, and upper bounds
    for arbitrary forced coordinates for every initial codeword. -/
variable {n h j : ℕ} {A T : Cube n}

def score (n h j ell a : ℕ) : ℝ :=
  (∑ k ∈ range (a+1), ((n-h).choose k:ℝ) * (h-j).choose (a-k) * coeff ell k) /
    (n-j).choose a

theorem fibre_size (hT : T ∈ supersets h A) (a k : ℕ) (hk : k ≤ a) :
    ((Aᶜ.powersetCard a).filter (fun U => (U \ T).card = k)).card =
      (n-h).choose k * (h-A.card).choose (a-k) := by
  obtain ⟨hAT,hTc⟩ := mem_sup.mp hT
  let W := Tᶜ.powersetCard k ×ˢ (T \ A).powersetCard (a-k)
  have cw : W.card = (n-h).choose k * (h-A.card).choose (a-k) := by
    unfold W
    rw [card_product,card_powersetCard,card_powersetCard,card_compl,
      Fintype.card_fin,card_sdiff hAT,hTc]
  rw [← cw]
  have info (u v : Cube n) (huv : (u,v) ∈ W) :
      u ⊆ Tᶜ ∧ v ⊆ T \ A ∧ u.card=k ∧ v.card=a-k ∧ Disjoint u T := by
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨hu,hu'⟩ := mem_powersetCard.mp hu
    obtain ⟨hv,hv'⟩ := mem_powersetCard.mp hv
    exact ⟨hu,hv,hu',hv',disjoint_left.mpr (fun _ hi => mem_compl.mp (hu hi))⟩
  refine card_nbij' (fun U => (U \ T,U ∩ T)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro U hU
    obtain ⟨hU,hd⟩ := mem_filter.mp hU
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hU
    have := card_inter_add_card_sdiff U T
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_,hd⟩,mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · exact fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
    · exact fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,mem_compl.mp (hu (mem_inter.mp h).1)⟩
    · dsimp only; omega
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv,hu',hv',hd⟩ := info u v huv
    have hvT : v ⊆ T := Subset.trans hv sdiff_subset
    have hd' : Disjoint u v := Disjoint.mono_right hvT hd
    dsimp only
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro i hi
      apply mem_compl.mpr
      rcases mem_union.mp hi with hi|hi
      · exact fun x => mem_compl.mp (hu hi) (hAT x)
      · exact (mem_sdiff.mp (hv hi)).2
    · rw [card_union_of_disjoint hd',hu',hv']; omega
    · rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint hd,sdiff_eq_empty_iff_subset.mpr hvT,
        union_empty,hu']
  · exact fun U _ => sdiff_union_inter U T
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv,_,_,hd⟩ := info u v huv
    have hvT : v ⊆ T := Subset.trans hv sdiff_subset
    dsimp only
    rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint hd,sdiff_eq_empty_iff_subset.mpr hvT,
        union_empty,union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union,
        inter_eq_left.mpr hvT]

theorem score_sum (hT : T ∈ supersets h A) (ell a : ℕ) :
    ∑ U ∈ Aᶜ.powersetCard a, coeff ell (U \ T).card =
      ∑ k ∈ range (a+1), ((n-h).choose k:ℝ) * (h-A.card).choose (a-k) * coeff ell k := by
  have hs : ∀ U ∈ Aᶜ.powersetCard a, (U \ T).card ∈ range (a+1) := by
    intro U hU
    rw [mem_range, Nat.lt_succ_iff, ← (mem_powersetCard.mp hU).2]
    exact card_le_card sdiff_subset
  rw [← sum_fiberwise_of_maps_to' (g:=fun U => (U \ T).card) hs (coeff ell)]
  apply sum_congr rfl
  intro k hk
  rw [sum_const,nsmul_eq_mul,fibre_size hT a k (Nat.le_of_lt_succ (mem_range.mp hk)),Nat.cast_mul]

theorem weight_score {G : Type*} (X : G → Cube n) (u : G)
    (ha : A.card ≤ h) (hn : h ≤ n) (ell : ℕ) :
    Mixture.weight A X h ell u = score n h A.card ell (X u \ A).card := by
  let R := X u \ A
  let a := R.card
  let W := Aᶜ.powersetCard a
  let Z := supersets h A
  let f (T : Cube n) := coeff ell (X u \ T).card
  let sum0 := ∑ k ∈ range (a+1), ((n-h).choose k:ℝ) * (h-A.card).choose (a-k) * coeff ell k
  have ws : W.card = (n-A.card).choose a := by
    unfold W
    rw [card_powersetCard,card_compl,Fintype.card_fin]
  have wr : R ∈ W := mem_powersetCard.mpr ⟨fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2,rfl⟩
  have wz : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,wr⟩)
  have zz : 0 < (Z.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup ha hn))
  have hi (U : Cube n) (hu : U ∈ W) :
      ∑ T ∈ Z, coeff ell (U \ T).card = ∑ T ∈ Z, f T := by
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hu
    rw [symmetric_sum A U R h ell (fun _ hi => mem_compl.mp (hu hi))
      (fun _ hz => (mem_sdiff.mp hz).2) hc]
    apply sum_congr rfl
    intro T ht
    have hs := (mem_sup.mp ht).1
    have he : R \ T = X u \ T := by
      ext i
      simp only [R,mem_sdiff]
      exact ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,fun hh => z.2 (hs hh)⟩,z.2⟩⟩
    rw [he]
  have aux : (∑ T ∈ Z, f T)*W.card = sum0 * Z.card := by
    calc
      _ = ∑ _U ∈ W, ∑ T ∈ Z, f T := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ = ∑ U ∈ W, ∑ T ∈ Z, coeff ell (U \ T).card := (sum_congr rfl hi).symm
      _ = ∑ T ∈ Z, ∑ U ∈ W, coeff ell (U \ T).card := sum_comm
      _ = ∑ _T ∈ Z, sum0 := sum_congr rfl (fun T ht => score_sum ht ell a)
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  change (∑ T ∈ Z, f T) / (Z.card:ℝ) = sum0 / ((n-A.card).choose a:ℝ)
  rw [← ws,div_eq_div_iff zz.ne' wz.ne']
  exact aux

variable {q : Fin j → ℕ}

/-- Conditional mean of the smoothed count before adding δ. -/
def hatMean (B : Assemble.Family n) (A : Cube n) (h ell : ℕ) (M : ℝ) :=
  (∑ P ∈ B, Mixture.weight A id h ell P) / M

theorem sum_smoothed (B : Assemble.Family n) (ell : ℕ) (δ M : ℝ)
    (ha : A.card ≤ h) (hn : h ≤ n) :
    ∑ T ∈ supersets h A, smoothed B ell δ M T =
      (supersets h A).card * (δ + hatMean B A h ell M) := by
  have hp : 0 < ((supersets h A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup ha hn))
  unfold smoothed hatMean Mixture.weight
  simp only [id_eq,sum_add_distrib,← mul_sum, sum_const,nsmul_eq_mul, div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  rw [mul_add,add_right_inj]
  generalize (∑ i ∈ B, ∑ x ∈ supersets h A, coeff ell (i \ x).card) = z
  ring_nf
  rw [mul_assoc _ ((supersets h A).card:ℝ),mul_inv_cancel₀ hp.ne',mul_one]

theorem hatMean_sum (e : Blocks q n) (a : Table q) (hq : ∀ i, 0 < q i)
    (A : Cube n) (h ell : ℕ) (M : ℝ) :
    hatMean (family e a) A h ell M =
      (∑ u, Mixture.weight A (node e a) h ell u) / M := by
  unfold hatMean family
  rw [sum_image (node_injective e a hq).injOn]
  rfl

theorem hatMean_trans (e : Blocks q n) (a : Table q) (hq : ∀ i, 0 < q i)
    (u : Bits j) (hj : j ≤ h) (hn : h ≤ n) (ell : ℕ) (δ M : ℝ) :
    hatMean (family e a) (node e a u) h ell M =
    hatMean (family e a) (node e a 0) h ell M := by
  have hh (v : Bits j) : (node e a v).card ≤ h := by rw [node_card];exact hj
  have hp : 0 < ((supersets h (node e a u)).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup (hh u) hn))
  have he := sum_shift e a u h _ (smooth_shift e a hq u ell δ M)
  rw [sum_smoothed _ _ _ _ (hh u) hn, sum_smoothed _ _ _ _ (hh 0) hn] at he
  have hc : (supersets h (node e a 0)).card = (supersets h (node e a u)).card := by
    rw [Forced.supersets_card (hh 0), Forced.supersets_card (hh u),node_card,node_card]
  rw [hc] at he
  exact add_left_cancel (mul_left_cancel₀ hp.ne' he)

/-- The realized distance profile of one matrix, before dividing by M. -/
def moment (n h ell : ℕ) (a : Table q) :=
  ∑ u : Bits j, score n h j ell (Mixture.misses (maps a) univ u)

theorem hatMean_eq (e : Blocks q n) (a : Table q) (hq : ∀ i, 0 < q i)
    (u : Bits j) (hj : j ≤ h) (hn : h ≤ n) (ell : ℕ) (M : ℝ) :
    hatMean (family e a) (node e a u) h ell M = moment n h ell a / M := by
  rw [hatMean_trans e a hq u hj hn ell 0 M,hatMean_sum e a hq]
  unfold moment
  congr 1
  refine sum_congr rfl (fun v _ => ?_)
  rw [weight_score (node e a) v (by rw [node_card]; exact hj) hn ell, node_card]
  exact congrArg (score n h j ell)
    (outside_count (maps a) univ (code e) (fun i _ => code_inj e i)
      (fun i _ k _ => code_disjoint e i k) v)

/-- Actual conditional mean with additional forced coordinates A4. -/
theorem hatMean_forced (e : Blocks q n) (a : Table q) (hq : ∀ i, 0 < q i)
    (v : Bits j) (E : Cube n) (ell : ℕ) {M : ℝ} (hm : 0 < M)
    (hn : 0<n) (hsize : 2*j ≤ n) (ha : j+E.card ≤ h)
    (hh : h ≤ n) (he : Disjoint (node e a v) E) :
    hatMean (family e a) (node e a v ∪ E) h ell M ≤
      (1+Forced.xi (n-j) (h-j) E.card)/2 * hatMean (family e a) (node e a v) h ell M := by
  have H := Forced.any_initial_mean (maps a) univ (code e) (fun i _ => code_inj e i)
      (fun i _ k _ => code_disjoint e i k) ell hn (by simpa using hsize) v
      (A := node e a v) rfl (by rw [node_card];exact ha) hh he
  rw [node_card] at H
  rw [hatMean_sum e a hq,hatMean_sum e a hq,← mul_div_assoc]
  exact div_le_div_of_nonneg_right H hm.le

theorem hatMean_nonneg (B : Assemble.Family n) (A : Cube n) (h ell : ℕ)
    {M : ℝ} (hm : 0<M) : 0 ≤ hatMean B A h ell M := by
  apply div_nonneg _ hm.le
  apply sum_nonneg
  intro P _
  exact div_nonneg (sum_nonneg (fun _ _ => (coeff_pos _ _).le)) (by positivity)

theorem hatMean_max (B : Assemble.Family n) (A : Cube n) (h ell : ℕ)
    {M : ℝ} (hm : 0<M) (ha : A.card ≤ h) (hn : h ≤ n) :
    hatMean B A h ell M ≤ B.card/M := by
  apply div_le_div_of_nonneg_right _ hm.le
  have hp : 0 < ((supersets h A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_sup ha hn))
  have point (P : Cube n) : Mixture.weight A id h ell P ≤ 1 := by
    unfold Mixture.weight
    rw [div_le_iff₀ hp,one_mul]
    have hx (T : Cube n) (_ht : T ∈ supersets h A) :
        coeff ell (id P \ T).card ≤ 1 := by
      have hh := coeff_mono ell (Nat.zero_le (id P \ T).card)
      simpa [coeff] using hh
    simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum hx
  simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum (s:=B) (fun P _ => point P)

/-- A finite criterion sufficient to initialize the analytic recursion.
    Bound is the *unscaled* mean, so the paper's F is δ + bound/M. -/
structure Good (n j h ell : ℕ) (δ M bound : ℝ) (B : Assemble.Family n) (H₀ : ℝ) : Prop where
  realized : Assemble.Realized n j B
  positive : 0 < H₀
  uniform : ∀ A ∈ B, Swap.cond h A (smoothed B ell δ M) = H₀
  inverse : H₀⁻¹ ≤ δ + bound/M
  initial : ∀ A ∈ B, hatMean B A h ell M ≤ bound/M
  forced : ∀ A ∈ B, ∀ E : Cube n, Disjoint A E → j+E.card ≤ h →
    hatMean B (A ∪ E) h ell M ≤
      min ((2:ℝ)^j/M) ((1+Forced.xi (n-j) (h-j) E.card)/2*(bound/M))

theorem good_of_moment (e : Blocks q n) (a : Table q) (hq : ∀ i, 0 < q i)
    (hn : 0 < n) (hsize : 2*j ≤ n) (hj : j ≤ h) (hh : h ≤ n)
    (ell : ℕ) {δ M bound : ℝ} (hd : 0<δ) (hm : 0<M) (hb : moment n h ell a ≤ bound) :
    Good n j h ell δ M bound (family e a)
      (Swap.cond h (node e a 0) (smoothed (family e a) ell δ M)) := by
  have ht (v : Bits j) : hatMean (family e a) (node e a v) h ell M ≤ bound/M := by
    rw [hatMean_eq e a hq v hj hh]
    exact div_le_div_of_nonneg_right hb hm.le
  have h0 : (node e a 0).card ≤ h := by rw [node_card]; exact hj
  have hreal := realized e a hq
  have hz := smooth_pos (family e a) ell hd hm
  refine ⟨hreal,cond_pos hz h0 hh,?_,?_,?_,?_⟩
  · intro A hA
    obtain ⟨u,_,rfl⟩ := mem_image.mp hA
    exact uniform_cond e a hq u hj ell δ M
  · have hpos := hd.trans_le (le_add_of_nonneg_right
      ((hatMean_nonneg _ _ _ _ hm).trans (ht 0)))
    apply cond_inverse hz hpos h0 hh
    rw [sum_smoothed _ _ _ _ h0 hh]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (ht 0) _) (by positivity)
  · intro A hA
    obtain ⟨u,_,rfl⟩ := mem_image.mp hA
    exact ht u
  · intro A hA E he ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp hA
    apply le_min
    · have hu : (node e a u ∪ E).card ≤ h := by
        rw [card_union_of_disjoint he,node_card]; exact ha
      have hx := hatMean_max (family e a) (node e a u ∪ E) h ell hm hu hh
      rw [(Assemble.realized_info hreal).2] at hx
      push_cast at hx
      exact hx
    · apply (hatMean_forced e a hq u E ell hm hn hsize ha hh he).trans
      have hxi := Forced.xi_nonneg (n-j) (h-j) E.card
      exact mul_le_mul_of_nonneg_left (ht u) (by positivity)

end TreeAudit.Prefix

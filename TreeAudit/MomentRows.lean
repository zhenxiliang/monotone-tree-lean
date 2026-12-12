import TreeAudit.MomentLoss

/-! The full-rank projections of the binary triangular prefix give a
uniform marginal for each block, with no joint-independence assumption. -/
namespace TreeAudit.Moment
open Finset Prefix Assemble Route
open scoped Classical
noncomputable section

variable {j h n : ℕ} {q : Fin j → ℕ}

theorem onto (a : Table q) (i : Fin j) (hq : q i ≤ i.val+1) :
    Function.Surjective (maps a i) := by
  intro z
  let u : Bits j := fun k => if h : i.val - k.val < q i then z ⟨_,h⟩ else 0
  refine ⟨u,?_⟩
  funext t
  change u (recent i t.val) + ∑ k ∈ early q i, u k * a i k t = z t
  have aux : (∑ k ∈ early q i, u k * a i k t) = 0 := by
    apply sum_eq_zero
    intro k hk
    have h : k.val + q i ≤ i.val := (mem_filter.mp hk).2
    rw [show u k = 0 by dsimp [u]; rw [dif_neg (by omega)],zero_mul]
  have x : i.val - (recent i t.val).val = t.val := Nat.sub_sub_self (by omega)
  rw [aux,add_zero]
  dsimp only [u]
  rw [dif_pos (x.trans_lt t.isLt)]
  exact congrArg z (Fin.ext x)

theorem marginal (a : Table q) (i : Fin j) (hq : q i ≤ i.val+1) (f : Slot q i → ℝ) :
    (∑ u, f (maps a i u)) =
      (Fintype.card (Bits j):ℝ) * ((∑ v, f v) / (2:ℝ)^q i) := by
  have aux (z : Slot q i) : (∑ u, f (maps a i u + z)) = ∑ u, f (maps a i u) := by
    obtain ⟨w,rfl⟩ := onto a i hq z
    simp_rw [←map_add]
    exact Equiv.sum_comp (Equiv.addRight w) (fun u => f (maps a i u))
  have eq : (∑ z, ∑ u, f (maps a i u + z)) =
      (∑ z : Slot q i, ∑ u, f (maps a i u)) := sum_congr rfl (fun z _ => aux z)
  rw [sum_comm,sum_const,nsmul_eq_mul,card_univ,slot_card] at eq
  have inner (u : Bits j) : (∑ z, f (maps a i u + z)) = ∑ z, f z :=
    Equiv.sum_comp (Equiv.addLeft (maps a i u)) f
  simp_rw [inner] at eq
  rw [sum_const,nsmul_eq_mul,card_univ] at eq
  push_cast at eq
  rw [←mul_div_assoc,eq_div_iff (by positivity),mul_comm]
  exact eq.symm

def absent (e : Blocks q n) (E : Cube n) (i : Fin j) : ℝ :=
  ((univ.filter (fun z => code e i z ∉ E)).card:ℝ)

theorem absent_lt (e : Blocks q n) (a : Table q) (E : Cube n) (i : Fin j)
    (hr : PrefixBridge.Reachable (family e a) E) :
    absent e E i ≤ (2:ℝ)^q i - 1 := by
  obtain ⟨X,hx,hs⟩ := hr
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  have hh : code e i (maps a i u) ∈ E := hs (mem_image_of_mem _ (mem_univ i))
  have lt : (univ.filter (fun z => code e i z ∉ E)).card < (univ : Finset (Slot q i)).card := by
    apply card_lt_card
    exact (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨maps a i u,mem_univ _, fun h => (mem_filter.mp h).2 hh⟩
  rw [card_univ,slot_card] at lt
  unfold absent
  rw [le_sub_iff_add_le]
  exact_mod_cast Nat.succ_le_of_lt lt

theorem absent_sum (e : Blocks q n) (E : Cube n) :
    ∑ i, absent e E i ≤ ((n-E.card:ℕ):ℝ) := by
  let f (x : Fin n) := if x ∉ E then (1 : ℝ) else 0
  calc
    _ = ∑ x, f (e x) := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro i _
      exact (sum_boole (fun z => code e i z ∉ E) univ).symm
    _ = ∑ x ∈ univ.image e, f x := (sum_image e.injective.injOn).symm
    _ ≤ ∑ x, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => by unfold f;split <;> simp)
    _ = _ := by
      unfold f
      rw [sum_boole,show univ.filter (fun x => x ∉ E) = Eᶜ by ext; simp,
        card_compl,Fintype.card_fin]

theorem misses_sum (e : Blocks q n) (a : Table q) (E : Cube n)
    (hq : ∀ i, 0 < q i ∧ q i ≤ i.val+1) :
    ∑ X ∈ family e a, ((X \ E).card:ℝ) =
      ((family e a).card:ℝ) * (∑ i, absent e E i / (2:ℝ)^q i) := by
  have hi := node_injective e a (fun i => (hq i).1)
  unfold family
  rw [sum_image hi.injOn,card_image_of_injective _ hi,card_univ]
  have point (u) : ((node e a u \ E).card:ℝ) =
      ∑ i, if code e i (maps a i u) ∉ E then (1:ℝ) else 0 := by
    have eq : node e a u \ E = (node e a u).filter (fun x => x ∉ E) := by
      ext; simp
    rw [eq,←sum_boole]
    unfold node Mixture.label
    rw [sum_image (fun i _ k _ he => code_disjoint e i k _ _ he)]
  simp_rw [point]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  have m := marginal a i (hq i).2 (fun z => if code e i z ∉ E then (1:ℝ) else 0)
  rw [sum_boole (fun z => code e i z ∉ E)] at m
  exact m

def excess (k : ℕ) : ℝ :=
  ((2:ℝ)^k-1) * max (1/(2:ℝ)^k - 1/8) 0

def missBound (q : Fin j → ℕ) (n h : ℕ) : ℝ :=
  ((n-h:ℕ):ℝ)/8 + ∑ i, excess (q i)

theorem prefix_missing (e : Blocks q n) (a : Table q) (h : ℕ)
    (hq : ∀ i, 0 < q i ∧ q i ≤ i.val+1) :
    MeanMiss (family e a) h (missBound q n h) := by
  intro E he hr
  rw [misses_sum e a E hq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have aux (i) (_h : i ∈ univ) :
      absent e E i / (2:ℝ)^q i ≤ absent e E i/8 + excess (q i) := by
    have nn : 0 ≤ absent e E i := Nat.cast_nonneg _
    have step := mul_le_mul_of_nonneg_left
      (le_max_left (1/(2:ℝ)^q i - 1/8) 0) nn
    have lt := mul_le_mul_of_nonneg_right (absent_lt e a E i hr)
      (le_max_right (1/(2:ℝ)^q i - 1/8) 0)
    unfold excess
    rw [←sub_le_iff_le_add',div_eq_mul_one_div,div_eq_mul_one_div (absent e E i),←mul_sub]
    exact step.trans lt
  refine (sum_le_sum aux).trans ?_
  rw [sum_add_distrib,←sum_div,missBound]
  have bound := absent_sum e E
  rw [mem_level.mp he] at bound
  exact add_le_add (div_le_div_of_nonneg_right bound (by norm_num)) le_rfl

/-- The selected prefix satisfies the smoothed mean and missing-count
conditions simultaneously. -/
theorem exists_prefix_missing (q : Fin j → ℕ) (hq : ∀ i, 0 < q i ∧ q i ≤ i.val+1)
    (hspace : ∑ i, 2^(q i) ≤ n) (hn : 0<n) (hj : j ≤ h) (hh : h ≤ n)
    (L : ℕ) {δ M bound : ℝ} (hd : 0<δ) (hm : 0<M)
    (hb : spectral n h L q ≤ bound) :
    ∃ B H₀, Good n j h L δ M bound B H₀ ∧ MeanMiss B h (missBound q n h) := by
  obtain ⟨e⟩ := blocks_exist hspace
  obtain ⟨a,ha⟩ := exists_table n h L q
  rw [tableMean_eq] at ha
  have h2 (i : Fin j) (_hi : i ∈ univ) : 2 ≤ 2^q i := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (hq i).1
  have hsum := sum_le_sum h2
  rw [sum_const,card_univ,Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
  exact ⟨_,_,good_of_moment e a (fun i => (hq i).1) hn (hsum.trans hspace)
    hj hh L hd hm (ha.trans hb),prefix_missing e a h hq⟩

end
end TreeAudit.Moment

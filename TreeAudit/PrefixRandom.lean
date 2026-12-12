import TreeAudit.PrefixMean

noncomputable section
open Finset
open scoped Classical
namespace TreeAudit.Prefix
variable {j n h : ℕ} {q : Fin j → ℕ}

/-- Average over the literal finite product of coefficient tables. -/
def tableMean (n h ell : ℕ) (q : Fin j → ℕ) : ℝ :=
  (∑ a : Table q, moment n h ell a) / Fintype.card (Table q)

theorem table_pos (q : Fin j → ℕ) : 0 < (Fintype.card (Table q) : ℝ) := by
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem exists_table (n h ell : ℕ) (q : Fin j → ℕ) :
    ∃ a : Table q, moment n h ell a ≤ tableMean n h ell q := by
  have htotal : ∑ a : Table q, moment n h ell a =
      ∑ _a : Table q, tableMean n h ell q := by
    rw [sum_const,nsmul_eq_mul,card_univ,tableMean,mul_div_cancel₀ _ (table_pos q).ne']
  obtain ⟨a,_,h⟩ := exists_le_of_sum_le univ_nonempty htotal.le
  exact ⟨a,h⟩

theorem exists_prefix_table (q : Fin j → ℕ) (hq : ∀ i, 0 < q i)
    (hspace : ∑ i, 2^(q i) ≤ n) (hn : 0<n) (hj : j ≤ h) (hh : h ≤ n)
    (ell : ℕ) {δ M : ℝ} (hd : 0<δ) (hm : 0<M) :
    ∃ B H₀, Good n j h ell δ M (tableMean n h ell q) B H₀ := by
  obtain ⟨e⟩ := blocks_exist hspace
  obtain ⟨a,ha⟩ := exists_table n h ell q
  have hsize : 2*j ≤ n := by
    have h2 (i : Fin j) (_hi : i ∈ univ) : 2 ≤ 2^q i := by
      simpa using Nat.pow_le_pow_right (by decide : 0<2) (hq i)
    have hsum := sum_le_sum h2
    rw [sum_const,card_univ,Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
    exact hsum.trans hspace
  exact ⟨_,_,good_of_moment e a hq hn hsize hj hh ell hd hm ha⟩


/-- The earliest nonzero bit is s (numbering from zero). -/
def First (u : Bits j) (s : Fin j) : Prop :=
  u s ≠ 0 ∧ ∀ k : Fin j, k.val < s.val → u k = 0

def matchProb (q : Fin j → ℕ) (s i : Fin j) : ℝ :=
  if i.val < s.val then 1 else if s.val + q i ≤ i.val then 1/(2:ℝ)^q i else 0

def spike (q : Fin j → ℕ) (i s : Fin j) (z : Slot q i) : Table q :=
  Function.update (0 : Table q) i (Function.update (0 : Fin j → Slot q i) s z)

theorem bit_one {b : Bit} (h : b ≠ 0) : b=1 := by
  have ht := ZMod.val_lt b
  have hn : b.val ≠ 0 := (ZMod.val_eq_zero b).not.mpr h
  apply ZMod.val_injective 2
  rw [ZMod.val_one]
  omega

theorem before (a : Table q) {s i : Fin j} {u : Bits j} (hu : First u s)
    (hi : i.val < s.val) : maps a i u = 0 := by
  have he : maps a i u = maps a i 0 :=
    row_restrict _ _ _ (fun k hk => hu.2 k (hk.trans_lt hi))
  rw [he,map_zero]

theorem forced (a : Table q) {s i : Fin j} {u : Bits j} (hu : First u s)
    (hi : s.val ≤ i.val) (hs : i.val < s.val+q i) : maps a i u ≠ 0 := by
  intro hz
  let v : Fin (q i) := ⟨i.val-s.val,by omega⟩
  have hp : recent i v.val = s := Fin.ext (Nat.sub_sub_self hi)
  have h := congrFun hz v
  change u (recent i v.val) + ∑ k ∈ early q i, u k*a i k v = 0 at h
  have hsum : ∑ k ∈ early q i, u k*a i k v = 0 := by
    refine sum_eq_zero (fun k hk => ?_)
    have : k.val + q i ≤ i.val := (mem_filter.mp hk).2
    rw [hu.2 k (by omega),zero_mul]
  rw [hp,hsum,add_zero] at h
  exact hu.1 h

theorem spike_here (a : Table q) {s i : Fin j} {u : Bits j} (hu : First u s)
    (hi : s.val+q i ≤ i.val) (z : Slot q i) :
    maps (a + spike q i s z) i u = maps a i u + z := by
  funext t
  change u (recent i t.val) + ∑ k ∈ early q i, u k * (a + spike q i s z) i k t =
    u (recent i t.val) + (∑ k ∈ early q i, u k * a i k t) + z t
  simp only [Pi.add_apply,mul_add,sum_add_distrib]
  have term : ∑ k ∈ early q i, u k * spike q i s z i k t = z t := by
    rw [sum_eq_single s]
    · simp [spike,bit_one hu.1]
    · intro k _ hk
      simp [spike,Function.update_of_ne hk]
    · exact fun hn => (hn (mem_filter.mpr ⟨mem_univ _,hi⟩)).elim
  rw [term,add_assoc]

theorem spike_other (a : Table q) {s i k : Fin j} (hki : k ≠ i)
    (z : Slot q i) : maps (a + spike q i s z) k = maps a k := by
  unfold maps
  simp [spike,Function.update_of_ne hki]

theorem misses_shift (a : Table q) {s i : Fin j} (u : Bits j)
    (z : Slot q i) {S : Finset (Fin j)} (hi : i ∉ S) :
    Mixture.misses (maps (a + spike q i s z)) S u =
      Mixture.misses (maps a) S u := by
  unfold Mixture.misses
  apply congrArg Finset.card
  ext k
  simp only [mem_filter]
  refine and_congr_right (fun hk => ?_)
  have hki : k ≠ i := by rintro rfl; contradiction
  rw [spike_other _ hki]

/-- The uniform table sum factors for a single row, while an arbitrary
    function of the other rows' distances is retained. -/
theorem match_weight (q : Fin j → ℕ) {i s : Fin j} {u : Bits j} (hu : First u s)
    {S : Finset (Fin j)} (hi : i ∉ S) (f : ℕ → ℝ) :
    ∑ a : Table q, (if maps a i u = 0 then f (Mixture.misses (maps a) S u) else 0) =
      matchProb q s i * ∑ a : Table q, f (Mixture.misses (maps a) S u) := by
  unfold matchProb
  split
  · rename_i his
    simp [before _ hu his]
  rename_i his
  split
  · rename_i hsi
    let F (a : Table q) := if maps a i u = 0 then f (Mixture.misses (maps a) S u) else 0
    have hsh (z : Slot q i) :
        (∑ a : Table q, F (a + spike q i s z)) = ∑ a : Table q, F a :=
      Equiv.sum_comp (Equiv.addRight (spike q i s z)) F
    have hv (a : Table q) :
        (∑ z : Slot q i, F (a + spike q i s z)) = f (Mixture.misses (maps a) S u) := by
      rw [sum_eq_single (-maps a i u)]
      · simp only [F,spike_here a hu hsi,misses_shift _ _ _ hi,add_neg_cancel,if_true]
      · intro z _ hz
        have hne : maps a i u + z ≠ 0 := fun eq => hz (neg_eq_of_add_eq_zero_right eq).symm
        simp only [F,spike_here a hu hsi,if_neg hne]
      · intro hz; exact (hz (mem_univ _)).elim
    have hcount : (2:ℝ)^(q i) * (∑ a : Table q, F a) =
        ∑ a : Table q, f (Mixture.misses (maps a) S u) := by
      calc
        _ = ∑ _z : Slot q i, ∑ a : Table q, F a := by
          rw [sum_const,nsmul_eq_mul,card_univ,slot_card,Nat.cast_pow,Nat.cast_ofNat]
        _ = ∑ z : Slot q i, ∑ a : Table q, F (a+spike q i s z) :=
          sum_congr rfl (fun z _ => (hsh z).symm)
        _ = ∑ a : Table q, ∑ z : Slot q i, F (a+spike q i s z) := sum_comm
        _ = _ := sum_congr rfl (fun a _ => hv a)
    rw [← hcount,← mul_assoc,one_div, inv_mul_cancel₀ (by positivity), one_mul]
  · rename_i hsi
    simp [forced _ hu (le_of_not_gt his) (lt_of_not_ge hsi)]
theorem sum_insert (q : Fin j → ℕ) {i s : Fin j} {u : Bits j} (hu : First u s)
    {S : Finset (Fin j)} (hi : i ∉ S) (f : ℕ → ℝ) :
    ∑ a : Table q, f (Mixture.misses (maps a) (insert i S) u) =
      matchProb q s i * ∑ a : Table q, f (Mixture.misses (maps a) S u) +
      (1-matchProb q s i) * ∑ a : Table q, f (Mixture.misses (maps a) S u + 1) := by
  let Y (a : Table q) := Mixture.misses (maps a) S u
  let F (r : ℕ) := f r - f (r+1)
  have eq (a : Table q) :
      f (Mixture.misses (maps a) (insert i S) u) =
        (if maps a i u=0 then F (Y a) else 0) + f (Y a+1) := by
    unfold F Y Mixture.misses
    rw [filter_insert]
    by_cases h : maps a i u = 0
    · simp [h]
    · simp only [if_pos h,if_neg h,zero_add]
      congr 1
      apply card_insert_of_not_mem; intro hv; simp only [mem_filter] at hv; exact hi hv.1
  simp only [eq,Y,sum_add_distrib]
  rw [match_weight _ hu hi F]
  unfold F
  rw [sum_sub_distrib]
  ring

def mass (q : Fin j → ℕ) (s : Fin j) (S D : Finset (Fin j)) : ℝ :=
  ∏ i ∈ S, if i ∈ D then 1-matchProb q s i else matchProb q s i

/-- Explicit finite probability formula, summing over the set D of
    coordinates where a path's label differs from the zero label. -/
def profile (q : Fin j → ℕ) (s : Fin j) (S : Finset (Fin j)) (f : ℕ → ℝ) : ℝ :=
  ∑ D ∈ S.powerset, mass q s S D * f D.card

private theorem profile_insert (q : Fin j → ℕ) (s : Fin j)
    {i : Fin j} {S : Finset (Fin j)} (hi : i ∉ S) (f : ℕ → ℝ) :
    profile q s (insert i S) f = matchProb q s i * profile q s S f +
      (1-matchProb q s i)*profile q s S (fun r => f (r+1)) := by
  have no (D : Finset (Fin j)) (hD : D ∈ S.powerset) : i ∉ D :=
    fun v => hi (mem_powerset.mp hD v)
  have hd : Disjoint S.powerset (S.powerset.image (insert i)) := by
    refine disjoint_left.mpr (fun D hD hdi => ?_)
    obtain ⟨T,_,rfl⟩ := mem_image.mp hdi
    exact no _ hD (mem_insert_self _ _)
  have hinj : Set.InjOn (fun D : Finset (Fin j) => insert i D) ↑S.powerset := by
    intro D hD E hE eq
    have hh := congrArg (fun Z : Finset (Fin j) => Z.erase i) eq
    simpa only [erase_insert (no _ hD),erase_insert (no _ hE)] using hh
  unfold profile
  rw [powerset_insert,sum_union hd,sum_image hinj,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro D hD
    unfold mass
    rw [prod_insert hi,if_neg (no _ hD),mul_assoc]
  · apply sum_congr rfl
    intro D hD
    have ht : mass q s S (insert i D) = mass q s S D := by
      unfold mass
      apply prod_congr rfl
      intro k hk
      have hki : k ≠ i := by rintro rfl; contradiction
      simp only [mem_insert,hki,false_or]
    rw [card_insert_of_not_mem (no _ hD)]
    unfold mass at ht ⊢
    rw [prod_insert hi,if_pos (mem_insert_self _ _),ht,mul_assoc]

/-- For every fixed first divergence and every real score function,
    the finite sum over the actual matrices gives the product distribution. -/
theorem profile_exact (q : Fin j → ℕ) {s : Fin j} {u : Bits j} (hu : First u s)
    (S : Finset (Fin j)) (f : ℕ → ℝ) :
    ∑ a : Table q, f (Mixture.misses (maps a) S u) =
      (Fintype.card (Table q):ℝ) * profile q s S f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [profile,mass,Mixture.misses]
  | @insert i S hi ih =>
    rw [sum_insert _ hu hi,profile_insert _ _ hi,ih f,ih (fun k => f (k+1))]
    ring


def tailSet (s : Fin j) := (partialSlots j (s.val+1))ᶜ

theorem mem_tailSet {s i : Fin j} : i ∈ tailSet s ↔ s.val < i.val := by
  simp [tailSet,partialSlots]
  omega

theorem tailSet_card (s : Fin j) : (tailSet s).card = j-(s.val+1) := by
  unfold tailSet
  rw [card_compl,partial_card (Nat.succ_le_of_lt s.isLt),Fintype.card_fin]

def bitsOfTail (s : Fin j) (R : Finset (Fin j)) : Bits j :=
  fun i => if i = s ∨ i ∈ R then 1 else 0

def tailOfBits (s : Fin j) (u : Bits j) : Finset (Fin j) :=
  (tailSet s).filter (fun i => u i ≠ 0)

theorem count_first (s : Fin j) :
    (univ.filter (fun u => First u s)).card = 2^(j-(s.val+1)) := by
  have hsize : (tailSet s).powerset.card = 2^(j-(s.val+1)) := by
    rw [card_powerset,tailSet_card]
  rw [← hsize]
  refine card_nbij' (tailOfBits s) (bitsOfTail s) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_powerset.mpr (filter_subset _ _)
  · intro R hR
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · simp [bitsOfTail]
    · intro i hi
      have hne : i ≠ s := by rintro rfl;omega
      have hnot : i ∉ R := fun hv =>
        (not_lt_of_ge hi.le) (mem_tailSet.mp (mem_powerset.mp hR hv))
      simp [bitsOfTail,hne,hnot]
  · intro u hu
    have hf : First u s := (mem_filter.mp hu).2
    funext i
    rcases lt_trichotomy i.val s.val with his|his|his
    · have hne : i ≠ s := by rintro rfl;omega
      simp [bitsOfTail,tailOfBits,hne,hf.2 _ his]
    · have he : i = s := Fin.ext his
      subst i
      simp [bitsOfTail,bit_one hf.1]
    · have hne : i ≠ s := by rintro rfl;omega
      by_cases hi : u i = 0
      · simp [bitsOfTail,tailOfBits,hne,hi]
      · simp [bitsOfTail,tailOfBits,hne,bit_one hi,mem_tailSet,his]
  · intro R hR
    ext i
    simp only [tailOfBits,mem_filter,mem_tailSet,bitsOfTail]
    constructor
    · rintro ⟨hi,hn⟩
      by_contra hnot
      have hne : i ≠ s := by rintro rfl;omega
      simp [hne,hnot] at hn
    · intro hi
      exact ⟨mem_tailSet.mp (mem_powerset.mp hR hi), by simp [hi]⟩

theorem first_unique {u : Bits j} (hu : u ≠ 0) :
    ∃! s : Fin j, First u s := by
  let R := univ.filter (fun k : Fin j => u k ≠ 0)
  have hr : R.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨s,hs,hmin⟩ := exists_min_image R Fin.val hr
  have hf : First u s := by
    refine ⟨(mem_filter.mp hs).2,fun k hk => ?_⟩
    by_contra hh
    exact (not_lt_of_ge (hmin k (mem_filter.mpr ⟨mem_univ _,hh⟩))) hk
  refine ⟨s,hf,fun k hk => Fin.ext ?_⟩
  exact le_antisymm (le_of_not_gt (fun e => hf.1 (hk.2 _ e)))
    (hmin k (mem_filter.mpr ⟨mem_univ _,hk.1⟩))

theorem partition_words (j : ℕ) (f : Bits j → ℝ) :
    (∑ u, f u) = f 0 + ∑ s : Fin j, ∑ u ∈ univ.filter (fun u => First u s), f u := by
  simp only [sum_filter]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (s:Fin j) (u:Bits j) => if First u s then f u else 0)]
  have hp (u : Bits j) :
      (∑ s, if First u s then f u else 0) = if u=0 then 0 else f u := by
    by_cases h : u=0
    · subst u; simp [First]
    · obtain ⟨s,hs,huniq⟩ := first_unique h
      rw [if_neg h,sum_eq_single s,if_pos hs]
      · exact fun k _ hne => if_neg (fun hk => hne (huniq k hk))
      · exact fun bad => (bad (mem_univ _)).elim
  simp only [hp]
  have hz : (∑ u : Bits j, if u = 0 then f u else 0) = f 0 := by simp
  calc
    _ = ∑ u : Bits j, ((if u=0 then f u else 0)+(if u=0 then 0 else f u)) := by
      apply sum_congr rfl
      intro u _
      by_cases e : u=0 <;> simp [e]
    _ = _ := by rw [sum_add_distrib,hz]

/-- A1-A2 finite expectation. The zeroth term is one; subsequent terms
    are indexed by the first position at which the input is nonzero. -/
def spectral (n h ell : ℕ) (q : Fin j → ℕ) : ℝ :=
  score n h j ell 0 + ∑ s : Fin j, (2:ℝ)^(j-(s.val+1)) *
    profile q s univ (score n h j ell)

theorem tableMean_eq (n h ell : ℕ) (q : Fin j → ℕ) :
    tableMean n h ell q = spectral n h ell q := by
  unfold tableMean moment
  rw [div_eq_iff (table_pos q).ne',sum_comm]
  rw [partition_words]
  unfold spectral
  rw [add_mul,sum_mul]
  congr 1
  · have hz (a : Table q) : Mixture.misses (maps a) univ 0 = 0 := by
      simp [Mixture.misses]
    simp only [hz,sum_const,nsmul_eq_mul,card_univ]
    ring
  · apply sum_congr rfl
    intro s _
    calc
      _ = ∑ _u ∈ univ.filter (fun u => First u s),
            (Fintype.card (Table q):ℝ)*profile q s univ (score n h j ell) := by
        exact sum_congr rfl (fun u hu => profile_exact q (mem_filter.mp hu).2 _ _)
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,count_first,Nat.cast_pow,Nat.cast_ofNat]
        ring

/-- A1-A4 with all code, permutation, distribution and moment choices
    discharged for any valid list of binary widths. -/
theorem exists_prefix (q : Fin j → ℕ) (hq : ∀ i, 0 < q i ∧ q i ≤ i.val+1)
    (hspace : ∑ i, 2^(q i) ≤ n) (hn : 0<n) (hj : j ≤ h) (hh : h ≤ n)
    (ell : ℕ) {δ M : ℝ} (hd : 0<δ) (hm : 0<M) :
    ∃ B H₀, Good n j h ell δ M (spectral n h ell q) B H₀ := by
  rw [← tableMean_eq]
  exact exists_prefix_table q (fun i => (hq i).1) hspace hn hj hh ell hd hm

end TreeAudit.Prefix

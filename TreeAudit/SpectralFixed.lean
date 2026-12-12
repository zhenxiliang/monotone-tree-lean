import TreeAudit.PrefixRandom
import TreeAudit.HallFixed

/-! Compute the coefficients of the first-divergence product with packed
    natural numbers. The base exceeds the sum of all coefficients, so
    the result has no carries. -/
open Finset hiding val
open TreeAudit.Prefix TreeAudit.PsiFixed TreeAudit.LogFixed TreeAudit.HallFixed
namespace TreeAudit.SpectralFixed

def product (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => product f k * f k

def widths (j : ℕ) (q : ℕ → ℕ) : Fin j → ℕ := fun i => q i.val
def width (q : ℕ → ℕ) (i : ℕ) := 2^(q i)
def same (q : ℕ → ℕ) (s i : ℕ) :=
  if i<s then width q i else if s + q i ≤ i then 1 else 0
def diff (q : ℕ → ℕ) (s i : ℕ) := width q i - same q s i
def scale (j : ℕ) (q : ℕ → ℕ) := product (width q) j
def radix (j : ℕ) (q : ℕ → ℕ) := scale j q + 1
def packed (j : ℕ) (q : ℕ → ℕ) (s z : ℕ) :=
  product (fun i => diff q s i * z + same q s i) j
def digit (j : ℕ) (q : ℕ → ℕ) (s a : ℕ) :=
  let b := radix j q
  packed j q s b / b^a % b

def counts (j : ℕ) (q : ℕ → ℕ) (a : ℕ) :=
  (if a=0 then scale j q else 0) +
  total (fun s => 2^(j-(s+1)) * digit j q s a) j

noncomputable section
variable {j : ℕ}

theorem product_eq (f : ℕ → ℕ) (k : ℕ) : product f k = ∏ i ∈ range k, f i := by
  induction k with
  | zero => simp [product]
  | succ i ih => rw [product,ih,prod_range_succ]

theorem product_fin (f : ℕ → ℕ) (k : ℕ) : product f k = ∏ i : Fin k, f i.val :=
  (product_eq _ _).trans (Fin.prod_univ_eq_prod_range _ _).symm

theorem total_fin (f : ℕ → ℕ) (k : ℕ) : total f k = ∑ i : Fin k, f i.val :=
  (total_eq _ _).trans (Fin.sum_univ_eq_sum_range _ _).symm

theorem scale_pos (j : ℕ) (q : ℕ → ℕ) : 0 < scale j q := by
  rw [scale,product_eq]
  exact prod_pos (fun i _ => by unfold width; positivity)

theorem same_le (q : ℕ → ℕ) (s i : ℕ) : same q s i ≤ width q i := by
  unfold same
  split
  · exact le_rfl
  · split
    · exact Nat.one_le_pow _ _ (by decide)
    · exact Nat.zero_le _

def weight (q : ℕ → ℕ) (s : ℕ) (D : Finset (Fin j)) :=
    ∏ i : Fin j, if i ∈ D then diff q s i.val else same q s i.val

def bySize (j : ℕ) (q : ℕ → ℕ) (s a : ℕ) :=
  ∑ D ∈ (univ : Finset (Fin j)).powerset.filter (fun D => D.card=a), weight q s D

theorem weight_split (q : ℕ → ℕ) (s : ℕ) (D : Finset (Fin j)) :
    weight q s D =
      (∏ i ∈ D, diff q s i.val) * (∏ i ∈ (univ \ D), same q s i.val) := by
  have e : univ.filter (fun i => i ∉ D) = univ \ D := by ext;simp
  rw [weight,prod_ite,filter_mem_eq_inter,univ_inter,e]

theorem packed_eq (j : ℕ) (q : ℕ → ℕ) (s z : ℕ) :
    packed j q s z =
      ∑ D ∈ (univ : Finset (Fin j)).powerset, weight q s D * z^D.card := by
  unfold packed
  rw [product_fin]
  rw [prod_add (fun i : Fin j => diff q s i.val * z) (fun i => same q s i.val)]
  apply sum_congr rfl
  intro D _
  rw [prod_mul_distrib,prod_const,weight_split]
  ring

theorem bySize_lt (q : ℕ → ℕ) (s a : ℕ) :
    bySize j q s a < radix j q := by
  have ht : packed j q s 1 = scale j q := by
    unfold packed scale
    rw [product_fin,product_fin]
    apply prod_congr rfl
    intro i _
    rw [mul_one,diff,Nat.sub_add_cancel (same_le _ _ _)]
  unfold bySize radix
  apply Nat.lt_succ_of_le
  rw [← ht,packed_eq]
  simp only [one_pow,mul_one]
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem pack_polynomial (j : ℕ) (q : ℕ → ℕ) (s z : ℕ) :
    packed j q s z = ∑ a ∈ range (j+1), bySize j q s a * z^a := by
  have hb : ∀ D ∈ (univ : Finset (Fin j)).powerset, D.card ∈ range (j+1) := by
    intro D _
    rw [mem_range,Nat.lt_succ_iff]
    simpa using card_le_univ D
  rw [packed_eq,← sum_fiberwise_of_maps_to (g:=Finset.card) hb]
  apply sum_congr rfl
  intro k _
  rw [bySize,sum_mul]
  exact sum_congr rfl (fun D hd => by rw [(mem_filter.mp hd).2])

private theorem digit_extract {b : ℕ} (hb : 0<b) (f : ℕ → ℕ)
    (hf : ∀ i, f i < b) (k d : ℕ) (hk : k<d) :
    (∑ i ∈ range d, f i*b^i) / b^k % b = f k := by
  induction d generalizing f k with
  | zero => omega
  | succ d ih =>
    have h : ∑ i ∈ range (d+1), f i*b^i =
        f 0 + b * ∑ i ∈ range d, f (i+1)*b^i := by
      rw [sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
      congr 1
      exact sum_congr rfl (fun i _ => by rw [pow_succ];ring)
    rw [h]
    cases k with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0)]
    | succ k =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hf 0),zero_add]
      exact ih (fun i => f (i+1)) (fun i => hf (i+1)) k (by omega)

theorem digit_eq (q : ℕ → ℕ) (s : ℕ) {a : ℕ} (ha : a ≤ j) :
    digit j q s a = bySize j q s a := by
  dsimp only [digit]
  rw [pack_polynomial]
  exact digit_extract (Nat.succ_pos _) (bySize j q s) (bySize_lt q s) a (j+1)
    (Nat.lt_succ_of_le ha)
theorem match_eq (q : ℕ → ℕ) (s i : Fin j) :
    matchProb (widths j q) s i = (same q s i : ℝ) / width q i := by
  have hw : (0:ℝ) < 2^(q i.val) := by positivity
  simp only [matchProb,widths,same,width]
  split
  · push_cast
    exact (div_self hw.ne').symm
  · split <;> push_cast <;> simp

theorem mass_eq (q : ℕ → ℕ) (s : Fin j) (D : Finset (Fin j)) :
    Prefix.mass (widths j q) s univ D = (weight q s D:ℝ)/scale j q := by
  rw [Prefix.mass,weight,scale,product_fin,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib]
  refine prod_congr rfl (fun i _ => ?_)
  rw [match_eq]
  split
  · have hw : (0:ℝ) < width q i := Nat.cast_pos.mpr (by unfold width; positivity)
    rw [diff,Nat.cast_sub (same_le _ _ _),sub_div,div_self hw.ne']
  · rfl

theorem profile_eq (q : ℕ → ℕ) (s : Fin j) (f : ℕ → ℝ) :
    profile (widths j q) s univ f =
      ∑ a ∈ range (j+1), (digit j q s a:ℝ) / scale j q * f a := by
  have hb : ∀ D ∈ (univ : Finset (Fin j)).powerset, D.card ∈ range (j+1) := by
    intro D _
    rw [mem_range,Nat.lt_succ_iff]
    simpa using card_le_univ D
  rw [profile,← sum_fiberwise_of_maps_to (g:=Finset.card) hb]
  apply sum_congr rfl
  intro k hk
  rw [digit_eq _ _ (Nat.le_of_lt_succ (mem_range.mp hk)),bySize,Nat.cast_sum,
    div_eq_mul_inv,sum_mul,sum_mul]
  apply sum_congr rfl
  intro D hd
  rw [mass_eq,div_eq_mul_inv,(mem_filter.mp hd).2]

theorem counts_eq (q : ℕ → ℕ) (j a : ℕ) :
    (counts j q a:ℝ)/scale j q =
      (if a=0 then 1 else 0) +
      ∑ s : Fin j, (2:ℝ)^(j-(s.val+1)) * ((digit j q s a:ℝ) / scale j q) := by
  have hp : 0 < (scale j q:ℝ) := Nat.cast_pos.mpr (scale_pos j q)
  rw [counts,Nat.cast_add,total_fin,Nat.cast_sum,add_div]
  congr 1
  · split
    · exact div_self hp.ne'
    · simp
  · rw [div_eq_mul_inv,sum_mul]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,mul_assoc]

theorem spectral_eq (n h j ell : ℕ) (q : ℕ → ℕ) :
    spectral n h ell (widths j q) =
      ∑ a ∈ range (j+1), (counts j q a:ℝ)/scale j q * score n h j ell a := by
  simp only [counts_eq, add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq', if_pos (mem_range.mpr (Nat.succ_pos j))]
  unfold spectral
  congr 1
  simp only [profile_eq,mul_sum,sum_mul]
  rw [sum_comm (s:=range (j+1))]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl (fun a _ => by ring)

end
end TreeAudit.SpectralFixed

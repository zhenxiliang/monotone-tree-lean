import TreeAudit.BudgetFixed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Finset hiding val
open TreeAudit.PsiFixed TreeAudit.BudgetFixed
namespace TreeAudit.LogFixed

noncomputable def term (z : ℝ) (i : ℕ) : ℝ :=
  2*(1/(2*(i:ℝ)+1))*z^(2*i+1)

theorem log_shift (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    HasSum (fun i => term ((x-1)/(x+1)) (i+k))
      (Real.log x - ∑ i ∈ range k, term ((x-1)/(x+1)) i) := by
  have H := Real.hasSum_log_one_add (sub_nonneg.mpr hx)
  rw [show x-1+2=x+1 by ring,show 1+(x-1)=x by ring] at H
  apply (hasSum_nat_add_iff (f:=term ((x-1)/(x+1))) k).mpr
  rw [sub_add_cancel]
  exact H

theorem log_lower (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    ∑ i ∈ range k, term ((x-1)/(x+1)) i ≤ Real.log x := by
  apply sub_nonneg.mp
  apply hasSum_le _ (hasSum_zero (α:=ℝ)) (log_shift x hx k)
  intro i
  have hz : 0 ≤ (x-1)/(x+1) := div_nonneg (sub_nonneg.mpr hx) (by linarith)
  unfold term
  positivity

theorem log2_upper : Real.log 2 - ∑ i ∈ range 32, term (1/3) i ≤
    18/(8*65*(3:ℝ)^65) := by
  have H := log_shift 2 (by norm_num) 32
  rw [show ((2:ℝ)-1)/(2+1)=1/3 by norm_num] at H
  have hg : HasSum (fun i : ℕ => (2/65*(1/3:ℝ)^65)*(1/9)^i)
      (18/(8*65*(3:ℝ)^65)) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/9)
      (by norm_num)).mul_left (2/65*(1/3:ℝ)^65)
    convert h using 1
    norm_num
  apply hasSum_le _ H hg
  intro i
  unfold term
  rw [show 2*(i+32)+1=65+2*i by omega,pow_add,pow_mul,show (1/3:ℝ)^2=1/9 by norm_num]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_eq_mul_one_div 2 65]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply one_div_le_one_div_of_le (by norm_num)
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) i]

theorem log2_lower : ∑ i ∈ range 32, term (1/3) i ≤ Real.log 2 := by
  have H := log_lower 2 (by norm_num) 32
  rw [show ((2:ℝ)-1)/(2+1)=1/3 by norm_num] at H
  exact H


/-- Explicit recursion on naturals makes the sum reduce in the kernel. -/
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

theorem total_eq (f : ℕ → ℕ) (k : ℕ) :
    total f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total,ih,sum_range_succ]

theorem total_real (f : ℕ → ℕ) (k : ℕ) :
    (total f k : ℝ) = ∑ i ∈ range k, (f i:ℝ) := by rw [total_eq,Nat.cast_sum]

def twoDen (k : ℕ) := (2*k+1)*3^(2*k+1)
def twoLo (Q : ℕ) := total (fun k => (2*Q)/twoDen k) 32
def twoHi (Q : ℕ) := twoLo Q + 32 + up (18*Q) (8*65*3^65)

theorem two_term (Q k : ℕ) :
    (Q:ℝ) * term (1/3) k = ((2*Q:ℕ):ℝ) / (twoDen k:ℝ) := by
  unfold term twoDen
  rw [div_pow,one_pow]
  push_cast
  field_simp
  ring

theorem round_upper (p q : ℕ) (hq : 0 < q) :
    (p:ℝ) / (q:ℝ) ≤ ((p/q:ℕ):ℝ) + 1 := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ p hq).le

theorem twoLo_le (Q : ℕ) : (twoLo Q : ℝ) ≤ Q * Real.log 2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left log2_lower (Nat.cast_nonneg Q))
  rw [twoLo,total_real,mul_sum]
  refine sum_le_sum (fun k _ => ?_)
  rw [two_term]
  exact down_real _ (by unfold twoDen; positivity)

theorem twoHi_ge (Q : ℕ) : (Q:ℝ)*Real.log 2 ≤ (twoHi Q:ℝ) := by
  have hsum : (Q:ℝ)*(∑ i ∈ range 32, term (1/3) i) ≤ (twoLo Q:ℝ)+32 := by
    have h (i : ℕ) (_ : i ∈ range 32) :
        (Q:ℝ)*term (1/3) i ≤ ((2*Q / twoDen i:ℕ):ℝ)+1 := by
      rw [two_term]
      exact round_upper _ _ (by unfold twoDen;positivity)
    have ht := sum_le_sum h
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,mul_one] at ht
    rw [twoLo,total_real]
    exact_mod_cast ht
  have htail : (Q:ℝ)*(18/(8*65*(3:ℝ)^65)) ≤ (up (18*Q) (8*65*3^65):ℝ) := by
    apply le_trans _ (up_real _ (by positivity : 0 < 8*65*3^65))
    push_cast
    exact le_of_eq (by ring)
  unfold twoHi
  push_cast
  linarith only [hsum,htail,mul_le_mul_of_nonneg_left log2_upper (Nat.cast_nonneg Q)]

/-- The sequence r, r*z, r*z*z, ... where z is the downward-rounded
    square of the reduced argument. -/
def odd (Q t : ℕ) : ℕ → ℕ
  | 0 => t
  | k+1 => odd Q t k * (t*t/Q) / Q

def localLo (Q a b : ℕ) := total (fun k =>
  2 * odd Q ((a-b)*Q/(a+b)) k / (2*k+1)) 32

theorem odd_le {Q t : ℕ} (hQ : 0<Q) {z : ℝ} (ht : (t:ℝ) ≤ Q*z)
    (_hz : 0 ≤ z) (k : ℕ) :
    (odd Q t k:ℝ) ≤ Q*z^(2*k+1) := by
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hs : ((t*t/Q:ℕ):ℝ) ≤ Q*z^2 := by
    apply (down_real _ hQ).trans
    rw [Nat.cast_mul]
    apply (div_le_iff₀ hp).mpr
    apply (mul_le_mul ht ht (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ht)).trans
    exact le_of_eq (by ring)
  induction k with
  | zero => simp [odd,ht]
  | succ k ih =>
    rw [odd]
    apply (down_real _ hQ).trans
    rw [Nat.cast_mul,div_le_iff₀ hp]
    apply (mul_le_mul ih hs (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ih)).trans
    rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_add z _ 2]
    exact le_of_eq (by ring)

theorem localLo_le {Q a b : ℕ} (hQ : 0<Q) (hb : 0<b) (hab : b ≤ a) :
    (localLo Q a b:ℝ) ≤ Q * Real.log ((a:ℝ)/b) := by
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hx : 1 ≤ (a:ℝ)/b := (le_div_iff₀ hp).mpr (by simpa using (Nat.cast_le (α:=ℝ)).mpr hab)
  let z := ((a:ℝ)/b - 1)/((a:ℝ)/b + 1)
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx) (by linarith)
  have ht : (((a-b)*Q/(a+b):ℕ):ℝ) ≤ Q*z := by
    apply (down_real _ (show 0<a+b by omega)).trans
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hab]
    have hzn : 0 < (a:ℝ)/b + 1 := by linarith
    have han : 0 < (a:ℝ)+b := by positivity
    unfold z
    apply le_of_eq
    rw [← mul_div_assoc,div_eq_div_iff han.ne' hzn.ne']
    field_simp
    ring_nf
    simp
  apply le_trans _ (mul_le_mul_of_nonneg_left (log_lower _ hx 32) (Nat.cast_nonneg Q))
  rw [localLo,total_real,mul_sum]
  apply sum_le_sum
  intro k _
  apply (down_real _ (show 0 < 2*k+1 by positivity)).trans
  rw [Nat.cast_mul]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (odd_le hQ ht hz k) (Nat.cast_nonneg _)) (by positivity)).trans
  unfold term z
  push_cast
  exact le_of_eq (by ring)

/-- A small structural estimate for the dyadic exponent. Eleven branches
    cover the entire range of the A certificates. It is checked before use. -/
def tryExponent : ℕ → ℕ → ℕ
  | 0,_ => 0
  | i+1,x =>
    let bit := 2^i
    if 2^bit ≤ x then bit + tryExponent i (x / (2^bit))
    else tryExponent i x

def exponent (x : ℕ) : ℕ :=
  let k := tryExponent 11 x
  if 2^k ≤ x ∧ x < 2^(k+1) then k else x.log2

theorem exponent_eq (x : ℕ) : exponent x = x.log2 := by
  unfold exponent
  dsimp only
  split
  · next hv =>
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_eq_of_pow_le_of_lt_pow hv.1 hv.2).symm
  · rfl

/-- Normalize x/y by its largest dyadic factor. This equals the bit-length
    procedure of the reference checker on all inputs x ≥ y > 0. -/
def lo (Q x y : ℕ) : ℕ :=
  let k := exponent (x/y)
  k * twoLo Q + localLo Q x (2^k*y)

def hi (Q x : ℕ) : ℕ :=
  let k := exponent x+1
  k * twoHi Q - lo Q (2^k) x

theorem lo_bound {Q x y : ℕ} (hQ : 0 < Q) (hy : 0 < y) (hxy : y ≤ x) :
    (lo Q x y:ℝ) ≤ Q * Real.log ((x:ℝ)/y) := by
  let k := (x/y).log2
  have hdiv : 0 < x/y := Nat.div_pos hxy hy
  have he : 2^k*y ≤ x := (Nat.le_div_iff_mul_le hy).mp (Nat.log2_self_le hdiv.ne')
  have hd : 0 < 2^k*y := by positivity
  have hp : 0 < (y:ℝ) := by positivity
  have hv := localLo_le hQ hd he
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hv
  have hfactor : (x:ℝ)/y = 2^k * ((x:ℝ)/(2^k*y)) := by field_simp; ring
  have hpos : 0 < (x:ℝ) := Nat.cast_pos.mpr (hy.trans_le hxy)
  rw [hfactor, Real.log_mul (by positivity) (by positivity),Real.log_pow]
  unfold lo
  rw [exponent_eq]
  change ((k*twoLo Q + localLo Q x (2^k*y):ℕ):ℝ) ≤ _
  rw [Nat.cast_add,Nat.cast_mul]
  linarith only [hv,mul_le_mul_of_nonneg_left (twoLo_le Q) (Nat.cast_nonneg k)]

theorem hi_bound {Q x : ℕ} (hQ : 0 < Q) (hx : 0 < x) :
    (Q:ℝ)*Real.log (x:ℝ) ≤ (hi Q x:ℝ) := by
  let k := x.log2+1
  have hx' : x ≤ 2^k := Nat.lt_log2_self.le
  have low := lo_bound hQ hx hx'
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_div (by positivity) (by positivity),Real.log_pow] at low
  have high := mul_le_mul_of_nonneg_left (twoHi_ge Q) (Nat.cast_nonneg k)
  have hp : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have nn := mul_nonneg (Nat.cast_nonneg Q) (Real.log_nonneg hp)
  have he : lo Q (2^k) x ≤ k*twoHi Q := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul]
    linarith only [low,high,nn]
  unfold hi
  rw [exponent_eq]
  change _ ≤ ((k*twoHi Q - lo Q (2^k) x:ℕ):ℝ)
  rw [Nat.cast_sub he,Nat.cast_mul]
  linarith only [low,high]

theorem lo_scaled {Q x y : ℕ} (hQ : 0 < Q) (hy : 0 < y) (hxy : y ≤ x) :
    val Q (lo Q x y) ≤ Real.log ((x:ℝ)/y) := by
  unfold val
  rw [div_le_iff₀ (Nat.cast_pos.mpr hQ),mul_comm]
  exact lo_bound hQ hy hxy

theorem hi_scaled {Q x : ℕ} (hQ : 0 < Q) (hx : 0 < x) :
    Real.log (x:ℝ) ≤ val Q (hi Q x) := by
  unfold val
  rw [le_div_iff₀ (Nat.cast_pos.mpr hQ),mul_comm]
  exact hi_bound hQ hx

end TreeAudit.LogFixed

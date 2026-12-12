import TreeAudit.Branch

/-! Kernel-evaluable natural-number arithmetic for the row polynomial. -/
open Finset
namespace TreeAudit.PsiFixed
open TreeAudit.Branch

/-- The natural ceiling division used by the checker. -/
def up (p q : ℕ) : ℕ := (p+q-1) / q

/-- Rounded law for adding two exponents. -/
def join (Q m a b : ℕ) : ℕ := a + b + up (a*b*m) (Q*Q)

/-- Square the half power and, if necessary, append one exponent. -/
def binaryFuel (Q m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1,k =>
    if k = 0 then 0
    else
      let b := binaryFuel Q m a fuel (k/2)
      let r := join Q m b b
      if k%2 = 0 then r else join Q m r a

def binary (Q m a k : ℕ) : ℕ := binaryFuel Q m a k k

/-- Fully executable upper endpoint, including the tiny-argument shortcut. -/
def poly (Q a m k : ℕ) : ℕ :=
  if a*m*10^10 ≤ Q*Q then up (2*a*Q*Q) (2*Q*Q-a*m)
  else binary Q m (up a k) k

noncomputable section

def val (Q a : ℕ) : ℝ := (a:ℝ) / Q

theorem val_nn (Q a : ℕ) : 0 ≤ val Q a := by unfold val; positivity

theorem up_nat (p : ℕ) {q : ℕ} (hq : 0 < q) : p ≤ up p q * q := by
  have hu : (p+q-1) / q < up p q + 1 := Nat.lt_succ_self _
  have h := (Nat.div_lt_iff_lt_mul hq).mp hu
  rw [add_mul,one_mul] at h
  omega

theorem up_real (p : ℕ) {q : ℕ} (hq : 0 < q) :
    (p:ℝ) / q ≤ (up p q:ℝ) :=
  (div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr (by exact_mod_cast up_nat p hq)

theorem val_up {Q : ℕ} (_hQ : 0 < Q) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    ((p:ℝ)/q)/Q ≤ val Q (up p q) :=
  div_le_div_of_nonneg_right (up_real _ hq) (Nat.cast_nonneg _)

theorem join_bound {Q : ℕ} (hQ : 0 < Q) (m a b : ℕ) :
    val Q a + val Q b + val Q a * val Q b * val Q m ≤ val Q (join Q m a b) := by
  have h := val_up hQ (a*b*m) (show 0<Q*Q by positivity)
  have ht : val Q a * val Q b * val Q m ≤ val Q (up (a*b*m) (Q*Q)) := by
    apply le_trans _ h
    unfold val
    push_cast
    exact le_of_eq (by ring)
  unfold join val at *
  push_cast
  rw [add_div,add_div]
  exact add_le_add_left ht _

private theorem one_advance {Q m a : ℕ} (hQ : 0<Q) (b : ℕ) :
    (1+val Q m*val Q a) * (1+val Q m*val Q b) ≤
      1+val Q m*val Q (join Q m a b) := by
  have h := mul_le_mul_of_nonneg_left (join_bound hQ m a b) (val_nn Q m)
  nlinarith only [h]

theorem fuel_bound {Q : ℕ} (hQ : 0 < Q) (m a fuel k : ℕ) (hf : k ≤ fuel) :
    (1+val Q m*val Q a)^k ≤ 1+val Q m*val Q (binaryFuel Q m a fuel k) := by
  induction fuel generalizing k with
  | zero =>
    have kz : k=0 := by omega
    simp [kz,binaryFuel,val]
  | succ fuel ih =>
    rw [binaryFuel]
    split
    · next e => simp [e,val]
    next hk =>
      have h0 := ih (k/2) (by omega)
      have hm := val_nn Q m
      have ha := val_nn Q a
      have h1 : (1 + val Q m*val Q a)^(2*(k/2)) ≤
          1 + val Q m*val Q (join Q m (binaryFuel Q m a fuel (k/2)) (binaryFuel Q m a fuel (k/2))) := by
        rw [two_mul,pow_add]
        have nn : 0 ≤ (1+val Q m*val Q a)^(k/2) := by positivity
        exact (mul_le_mul h0 h0 nn (nn.trans h0)).trans (one_advance hQ _)
      dsimp only
      split
      · next he =>
        conv_lhs => arg 2; rw [show k=2*(k/2) by omega]
        exact h1
      · next ho =>
        conv_lhs => arg 2; rw [show k=2*(k/2)+1 by omega]
        rw [pow_succ]
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (one_advance hQ _)

theorem binary_bound {Q : ℕ} (hQ : 0 < Q) (m a k : ℕ) :
    (1+val Q m*val Q a)^k ≤ 1+val Q m*val Q (binary Q m a k) :=
  fuel_bound hQ m a k k le_rfl

theorem binary_psi {Q k m : ℕ} (hQ : 0<Q) (hk : 0<k) (hm : 0<m) (a : ℕ) :
    psi k (val Q a) (val Q m) ≤ val Q (binary Q m (up a k) k) := by
  have hmp : 0 < val Q m := by unfold val; positivity
  have ha := val_nn Q a
  have hup : val Q a / k ≤ val Q (up a k) := by
    unfold val
    rw [div_right_comm]
    exact val_up hQ a hk
  have he : 1 + val Q m * val Q a / k ≤ 1+val Q m * val Q (up a k) := by
    rw [mul_div_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hup hmp.le) _
  have hi := (pow_le_pow_left₀ (by positivity) he k).trans (binary_bound hQ m (up a k) k)
  apply le_of_mul_le_mul_left _ hmp
  rw [mul_psi]
  linarith only [hi]

/-- Pair the i-th summand with the reflected summand. This direct estimate
    does not invoke transcendental functions. -/
theorem paired_sum (k : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    2 * (∑ i ∈ range k, z^i) ≤ (k:ℝ) * (1+z^k) := by
  have term (i : ℕ) (hi : i ∈ range k) :
      z^i + z^(k-1-i) ≤ 1+z^k := by
    have hk := mem_range.mp hi
    have h := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n:=i) hz))
      (sub_nonneg.mpr (one_le_pow₀ (n:=k-1-i) hz))
    have h2 : z^i * z^(k-1-i) ≤ z^k := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hz (by omega)
    nlinarith only [h,h2]
  have h := sum_le_sum term
  rw [sum_add_distrib, sum_range_reflect (fun i => z^i),sum_const,card_range,nsmul_eq_mul,
    ← two_mul] at h
  exact h

theorem psi_rational {k : ℕ} (hk : 0 < k) {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m)
    (ht : m*x < 2) : psi k x m ≤ 2*x/(2-m*x) := by
  have hpos : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  let z := 1 + m*x/k
  have hz : 1 ≤ z := le_add_of_nonneg_right (by positivity)
  have hmul : psi k x m = (x/k)*∑ i ∈ range k, z^i := by
    rw [mul_sum];rfl
  have hdouble : 2*psi k x m ≤ x*(1+z^k) := by
    calc
      _ = x/k*(2*∑ i ∈ range k, z^i) := by rw [hmul];ring
      _ ≤ x/k*((k:ℝ)*(1+z^k)) :=
        mul_le_mul_of_nonneg_left (paired_sum k hz) (by positivity)
      _ = _ := by rw [← mul_assoc,div_mul_cancel₀ _ hpos.ne']
  have hp : z^k = 1+m*psi k x m := by rw [mul_psi];unfold z;ring
  rw [hp] at hdouble
  rw [le_div_iff₀ (sub_pos.mpr ht)]
  nlinarith only [hdouble]

theorem tiny_bound {Q a m k : ℕ} (hQ : 0<Q) (hk : 0<k)
    (hcut : a*m*10^10 ≤ Q*Q) :
    psi k (val Q a) (val Q m) ≤ val Q (up (2*a*Q*Q) (2*Q*Q-a*m)) := by
  have hnat : a*m < 2*Q*Q := by
    rw [mul_assoc 2 Q Q]
    have h : 0 < Q*Q := by positivity
    omega
  have hreal : (a:ℝ)*m < 2*Q*Q := by exact_mod_cast hnat
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have ht : val Q m * val Q a < 2 := by
    unfold val
    rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
    nlinarith only [hreal]
  apply (psi_rational hk (val_nn Q a) (val_nn Q m) ht).trans
  apply le_trans _ (val_up hQ _ (Nat.sub_pos_of_lt hnat))
  apply le_of_eq
  rw [Nat.cast_sub hnat.le]
  push_cast
  have hneq := (sub_pos.mpr hreal).ne'
  rw [div_div,div_eq_div_iff (sub_pos.mpr ht).ne' (mul_ne_zero hneq hp.ne')]
  unfold val
  field_simp
  ring

/-- The two natural-number branches bound the polynomial uniformly.
    The inputs x and y need not lie on the fixed-point grid. -/
theorem poly_bound {Q a m k : ℕ} (hQ : 0<Q) (hk : 0<k)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : x ≤ val Q a) (hm : y ≤ val Q m) :
    psi k x y ≤ val Q (poly Q a m k) := by
  apply (psi_mono k hx hy ha hm).trans
  unfold poly
  split
  · next he => exact tiny_bound hQ hk he
  · next he =>
    have hmp : 0 < m := Nat.pos_of_ne_zero (by intro eq; simp [eq] at he)
    exact binary_psi hQ hk hmp a

end
end TreeAudit.PsiFixed

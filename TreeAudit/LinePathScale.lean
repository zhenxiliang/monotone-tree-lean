import TreeAudit.LineEndpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! C4 and C5. Bounds for u_i(t), including the small endpoint
t₀=ceil(7n/50), the two monotonicity switches, and a geometric start. -/
namespace TreeAudit.LinePathScale
open TreeAudit.LineBands TreeAudit.LineEndpoint Finset
noncomputable section

def H : ℝ := 120/100
def q : ℝ := 174/1000
def s : ℝ := 696/1000
def t₀ (n : ℕ) := (7*n+49)/50
def pivot (n : ℕ) := 130*n/1000

variable {n d j a b t i k B : ℕ}

theorem nonneg (n t i : ℕ) : 0 ≤ u n t i := by unfold u; positivity

theorem succ_steps (f : ℕ → ℝ) (h : a ≤ b) (g : ∀ i, a ≤ i → i < b → f (i+1) ≤ f i) :
    f b ≤ f a := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih => exact (g b h (by omega)).trans (ih (fun i hi hj => g i hi (by omega)))

theorem inc_steps (f : ℕ → ℝ) (h : a ≤ b) (g : ∀ i, a ≤ i → i < b → f i ≤ f (i+1)) :
    f a ≤ f b := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih => exact (ih (fun i hi hj => g i hi (by omega))).trans (g b h (by omega))

theorem max_index (ha : a ≤ i) (hb : i ≤ b) (hbt : b ≤ t) (htn : t ≤ n) :
    u n t i ≤ max (u n t a) (u n t b) := by
  rcases le_total (n+i) (2*t+2) with l|l
  · refine le_max_of_le_left (succ_steps (u n t) ha ?_)
    intro r _ hr
    have hh := rise_eq (i:=r) (by omega) htn
    have ratio : ((n-r:ℕ):ℝ) ≤ 2*((t+1-r:ℕ):ℝ) := by
      exact_mod_cast (show n-r ≤ 2*(t+1-r) by omega)
    have hp : (0:ℝ)<((t+1-r:ℕ):ℝ) := by exact_mod_cast (show 0<t+1-r by omega)
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2*((t+1-r:ℕ):ℝ) by positivity)
    rw [hh]
    exact mul_le_mul_of_nonneg_left ratio (nonneg _ _ _)
  · refine le_max_of_le_right (inc_steps (u n t) hb ?_)
    intro r hr hj
    have hh := rise_eq (i:=r) (by omega) htn
    have ratio : 2*((t+1-r:ℕ):ℝ) ≤ ((n-r:ℕ):ℝ) := by
      exact_mod_cast (show 2*(t+1-r) ≤ n-r by omega)
    have hp : (0:ℝ)<((t+1-r:ℕ):ℝ) := by exact_mod_cast (show 0<t+1-r by omega)
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2*((t+1-r:ℕ):ℝ) by positivity)
    rw [hh]
    exact mul_le_mul_of_nonneg_left ratio (nonneg _ _ _)

theorem max_time (hj : j ≤ a) (ha : a ≤ t) (hb : t ≤ b) (hbn : b ≤ n) :
    u n t j ≤ max (u n a j) (u n b j) := by
  rcases le_total (3*t+4) (n+2*j) with l|l
  · refine le_max_of_le_left (succ_steps (fun v => u n v j) ha ?_)
    intro r hr ht
    have hh := back_eq (j:=j) (t:=r+1) (by omega) (by omega : r+1 ≤ n)
    rw [Nat.add_sub_cancel] at hh
    have ratio : 2*((r+1+1-j:ℕ):ℝ) ≤ ((n-(r+1)+1:ℕ):ℝ) := by
      exact_mod_cast (show 2*(r+1+1-j) ≤ n-(r+1)+1 by omega)
    have hp : 0 < ((n-(r+1)+1:ℕ):ℝ) := by positivity
    apply le_of_mul_le_mul_right _ hp
    rw [← hh]
    exact mul_le_mul_of_nonneg_left ratio (nonneg _ _ _)
  · refine le_max_of_le_right (inc_steps (fun v => u n v j) hb ?_)
    intro r hr ht
    have hh := back_eq (j:=j) (t:=r+1) (by omega) (by omega : r+1 ≤ n)
    rw [Nat.add_sub_cancel] at hh
    have ratio : ((n-(r+1)+1:ℕ):ℝ) ≤ 2*((r+1+1-j:ℕ):ℝ) := by
      exact_mod_cast (show n-(r+1)+1 ≤ 2*(r+1+1-j) by omega)
    have hp : 0 < ((r+1+1-j:ℕ):ℝ) := by exact_mod_cast (show 0<r+1+1-j by omega)
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2*((r+1+1-j:ℕ):ℝ) by positivity)
    rw [hh]
    exact mul_le_mul_of_nonneg_left ratio (nonneg _ _ _)

/-- Binomial lower bound obtained directly from the falling factorial. -/
theorem bin_lower {r : ℝ} (hr : 0 ≤ r) (_hk : k ≤ n)
    (h : r*k ≤ ((n+1-k : ℕ):ℝ)) :
    r^k ≤ (n.choose k : ℝ) := by
  have hfac : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have hpos : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  apply le_trans _ (Nat.pow_le_choose k n (α:=ℝ))
  apply (le_div_iff₀ hpos).mpr
  exact (mul_le_mul_of_nonneg_left hfac (pow_nonneg hr k)).trans
    (by rw [← mul_pow];exact pow_le_pow_left₀ (by positivity) h _)

theorem early_power (hk : 60 ≤ k) : 10^12*(25*k)^4 < 3^k := by
  induction k,hk using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have hpow := Nat.pow_le_pow_left (show 9*(m+1) ≤ 10*m by omega) 4
    have ha : (25*(m+1))^4 ≤ 3*(25*m)^4 := by
      have h := Nat.mul_le_mul_left (25^4) hpow
      linarith only [h,Nat.zero_le (m^4)]
    rw [pow_succ]
    calc
      _ ≤ 10^12*(3*(25*m)^4) := Nat.mul_le_mul_left _ ha
      _ = 10^12*(25*m)^4*3 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem first_bound (h : Safe n j B) (hn : 650 ≤ n) (hdn : d ≤ n) :
    M n d j * u n (t₀ n) j < (494:ℝ)/10000*n*q^8 := by
  let v := t₀ n-j
  have hf := h.fits
  have hfix := h.fixed
  have hz : 60 ≤ v ∧ n ≤ 25*v ∧ 6*v ≤ n-j+1-v ∧ v+1 ≤ n ∧ v ≤ n-j := by
    unfold v t₀
    omega
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm : M n d j ≤ (n:ℝ)^4 := by
    have hdn' : (d:ℝ) ≤ n := by exact_mod_cast hdn
    unfold M
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (show 2*((d:ℝ)/n) ≤ 2 by linarith [(div_le_one hn').mpr hdn']) j) ?_
    exact_mod_cast h.binary
  have c : (6:ℝ)^v ≤ ((n-j).choose v : ℝ) :=
    bin_lower (by norm_num) hz.2.2.2.2 (by exact_mod_cast hz.2.2.1)
  have htop : (t₀ n+1-j:ℕ) ≤ n := by unfold v at hz;omega
  have y : u n (t₀ n) j ≤ (n:ℝ) / 3^v := by
    unfold u
    apply (div_le_div_iff₀ (lt_of_lt_of_le (by positivity : (0:ℝ)<6^v) c) (by positivity)).mpr
    rw [mul_assoc,← mul_pow,show (2:ℝ)*3=6 by norm_num]
    exact mul_le_mul (by exact_mod_cast htop) c (by positivity) hn'.le
  have tiny : (10:ℝ)^12*(n:ℝ)^4 < 3^v := by
    exact_mod_cast (Nat.mul_le_mul_left (10^12) (Nat.pow_le_pow_left hz.2.1 4)).trans_lt
      (early_power hz.1)
  calc
    _ ≤ (n:ℝ)^4*(n/3^v) := mul_le_mul hm y (nonneg _ _ _) (by positivity)
    _ < (n:ℝ)/10^12 := by
      rw [← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith only [mul_lt_mul_of_pos_left tiny hn']
    _ < _ := by unfold q;linarith


theorem early_bound (h : Safe n j B) (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hdn : d ≤ n) (hR : (2:ℝ)^d/(n.choose d : ℝ) < 325/1000)
    (ht : t₀ n ≤ t) (htd : t ≤ d-9) :
    M n d j * u n t j < 494/10000*n * q^8 := by
  have hf := h.fits
  have hfix := h.fixed
  have h0 : j ≤ t₀ n := by unfold t₀;omega
  have mm : 0 ≤ M n d j := by unfold M;positivity
  have he := last_nine h hn hp hdn hR 8 le_rfl
  rw [show d-1-8=d-9 by omega] at he
  have bound := mul_le_mul_of_nonneg_left (max_time h0 ht htd (by omega : d-9 ≤ n)) mm
  rw [mul_max_of_nonneg _ _ mm] at bound
  exact bound.trans_lt (max_lt (first_bound h hn hdn) he)

theorem geometric (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hd : d ≤ t+9) (ht : t ≤ n) (hi : i ≤ pivot n) (hji : j ≤ i) :
    u n t i ≤ u n t j * s^(i-j) := by
  induction i,hji using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hsmall : 1000*i ≤ 130*n := by unfold pivot at *;omega
    rw [show i+1-j=i-j+1 by omega,pow_succ,← mul_assoc]
    exact (rise_bound hn hp hd ht hsmall).trans (by
      rw [mul_comm (696/1000:ℝ)]
      exact mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num [s]))

/-- Bound the early endpoint mass of the monitor, and the corresponding
mass at terminal layers, with the gamma factors not yet applied. -/
theorem start_cost (h : Safe n j B) (hn : 650 ≤ n) (ht : t₀ n ≤ t)
    (hm : M n d j * u n t j < 494/10000*n * q^k) :
    M n d j * (delta+D j B) * u n t j < 924/10000*n*q^k ∧
    M n d j * (delta+D j B) * u n t j * ((t:ℝ)+1)/((t:ℝ)+1-j) <
      924/10000*n*q^k / (64/100) := by
  have mt : 0 ≤ M n d j := by unfold M;positivity
  have mu := mul_nonneg mt (nonneg n t j)
  have first : M n d j * (delta+D j B) * u n t j < 924/10000*n*q^k := by
    have hl := mul_le_mul_of_nonneg_right h.mean mu
    have hp : (0:ℝ)<n*(q^k) := by
      have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
      unfold q; positivity
    unfold delta
    linarith only [hl,hm,hp]
  refine ⟨first,?_⟩
  have hf := h.fits
  have hfix := h.fixed
  have hden : (100:ℝ)*j ≤ 36*t := by
    exact_mod_cast (show 100*j≤36*t by unfold t₀ at ht;omega)
  have p : 0 < (t:ℝ)+1-j := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  have cap : (0:ℝ) ≤ 924/10000*n*q^k := by unfold q; positivity
  apply (div_lt_div_iff₀ p (by norm_num)).mpr
  have m := mul_lt_mul_of_pos_right first (show 0 < (t:ℝ)+1 by positivity)
  have z := mul_le_mul_of_nonneg_right (show 64/100*((t:ℝ)+1) ≤ (t:ℝ)+1-j by
    linarith only [hden]) cap
  linarith only [m,z]

end
end TreeAudit.LinePathScale

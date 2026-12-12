import TreeAudit.Tree
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace TreeAudit.Asymptotic
open Finset

/-!
C1, with integer weights rather than numerical logarithms.
Use the mode for weights (139,41) on the high-dimension side, and
monotonicity of the weights (387,113) on the low-dimension side.
-/
variable {a b n k j d : ℕ}

def wt (a b n k : ℕ) : ℕ := a^k * b^(n-k)

theorem wt_step (hkn : k < n) :
    b * wt a b n (k+1) = a * wt a b n k := by
  unfold wt
  have h : n-k = n-(k+1)+1 := by omega
  rw [h,pow_succ,pow_succ]
  ac_rfl

theorem wt_mono (hab : b ≤ a) (hkj : k ≤ j) (hjn : j ≤ n) :
    wt a b n k ≤ wt a b n j := by
  unfold wt
  rw [show n-k = j-k+(n-j) by omega, pow_add]
  calc
    _ ≤ a^k * (a^(j-k) * b^(n-j)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _))
    _ = _ := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hkj]

theorem wt_pow (r : ℕ) :
    wt a b n k ^ r = wt a b (n*r) (k*r) := by
  unfold wt
  rw [mul_pow,← pow_mul,← pow_mul,Nat.sub_mul]

theorem wt_cat {m : ℕ} (hkn : k ≤ n) (hjm : j ≤ m) :
    wt a b n k * wt a b m j = wt a b (n+m) (k+j) := by
  unfold wt
  rw [show n+m-(k+j) = n-k+(m-j) by omega,pow_add,pow_add]
  ac_rfl

theorem binom_sum (a b n : ℕ) :
    ∑ i ∈ range (n+1), wt a b n i * n.choose i = (a+b)^n := by
  simpa only [wt,Nat.cast_id] using (add_pow a b n).symm

/-- Any tail can be bounded by the binomial generating function. -/
theorem weighted_tail (hab : b ≤ a) (n d : ℕ) :
    wt a b n d * G n d ≤ (a+b)^n := by
  rw [G,mul_sum,← binom_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show Icc d n ⊆ range (n+1) from fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2))
    (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_right _ (wt_mono hab (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)

/-- Successive-term recurrence for binomial weights. -/
theorem binom_step (a b : ℕ) (hkn : k < n) :
    (b*(k+1)) * (wt a b n (k+1) * n.choose (k+1)) =
      (a*(n-k)) * (wt a b n k * n.choose k) := by
  calc
    _ = (b*wt a b n (k+1)) * (n.choose (k+1)*(k+1)) := by ac_rfl
    _ = _ := by rw [wt_step hkn,Nat.choose_succ_right_eq];ac_rfl

theorem mode (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∃ k, k ≤ n ∧ a*n ≤ (a+b)*k+b ∧ (a+b)*k ≤ a*(n+1) ∧
      (a+b)^n ≤ (n+1)*(wt a b n k * n.choose k) := by
  let M := fun i => wt a b n i * n.choose i
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range (n+1)) M (show (range (n+1)).Nonempty from ⟨0, mem_range.mpr (by omega)⟩)
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have mpos (i : ℕ) (hi : i ≤ n) : 0 < M i :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hb)) (Nat.choose_pos hi)
  refine ⟨k,hkn,?_,?_,?_⟩
  · rcases hkn.eq_or_lt with he|hl
    · subst k; nlinarith
    have up := Nat.mul_le_mul_left (b*(k+1))
      (hmax (k+1) (mem_range.mpr (Nat.succ_lt_succ hl)))
    unfold M at up
    rw [binom_step a b hl] at up
    have l := Nat.le_of_mul_le_mul_right up (mpos k hkn)
    rw [Nat.mul_sub_left_distrib] at l
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at l ⊢
    omega
  · cases k with
    | zero => simp
    | succ i =>
      have lo := Nat.mul_le_mul_left (a*(n-i)) (hmax i (mem_range.mpr (by omega)))
      unfold M at lo
      rw [← binom_step a b hkn] at lo
      have h := Nat.le_of_mul_le_mul_right lo (mpos (i+1) hkn)
      rw [Nat.mul_sub_left_distrib] at h
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at h ⊢
      omega
  · simpa only [M,binom_sum,card_range,smul_eq_mul] using
      sum_le_card_nsmul (range (n+1)) M (M k) hmax


/-- Raise both sides to an integer power before comparing exponents. -/
theorem wt_bound {p q : ℕ} (hab : b ≤ a) (hp : p ≤ q)
    (hk : k*q ≤ p*n) :
    wt a b n k ^ q ≤ wt a b q p ^ n := by
  rw [wt_pow,wt_pow,Nat.mul_comm q n]
  exact wt_mono hab hk (by rw [mul_comm n]; exact Nat.mul_le_mul_right _ hp)

/-- The mode can be just above the intended density, by less than 1. -/
theorem wt_slack {p q z : ℕ} (hb : 0 < b) (hab : b ≤ a) (hp : p ≤ q)
    (hkn : k ≤ n) (ha : a ≤ z*b) (hk : k*q ≤ p*n+q) :
    wt a b n k ^ q ≤ z^q * wt a b q p ^ n := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=q) hb)
  calc
    _ = wt a b (n*q+q) (k*q) := by
      rw [wt_pow]
      have eq0 : wt a b q 0 = b^q := by simp [wt]
      have e := wt_cat (a:=a) (b:=b) (Nat.mul_le_mul_right q hkn) (Nat.zero_le q)
      simpa only [eq0,Nat.add_zero] using e
    _ ≤ wt a b (n*q+q) (p*n+q) :=
      wt_mono hab hk (Nat.add_le_add_right (by rw [mul_comm n]; exact Nat.mul_le_mul_right _ hp) _)
    _ = wt a b q p ^ n * a^q := by
      rw [wt_pow, Nat.mul_comm q n]
      have e := wt_cat (a:=a) (b:=b) (m:=q)
        (show p*n ≤ n*q by rw [mul_comm n];exact Nat.mul_le_mul_right _ hp) (le_refl q)
      simpa only [wt,Nat.sub_self,pow_zero,mul_one] using e.symm
    _ ≤ wt a b q p ^ n * (z*b)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
    _ = _ := by rw [mul_pow]; ring


/-- Strong enough geometric decay to absorb the mode and its rounding error. -/
theorem decay (hn : 12698 ≤ n) : 7*(n+1)*999^n < 1000^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = (7*(n+1+1)*999)*999^n := by ring
      _ ≤ (7*(n+1)*1000)*999^n := Nat.mul_le_mul_right _ (by omega)
      _ = 7*(n+1)*999^n * 1000 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

private theorem good_base :
    wt 278 41 180 139 * 1000^180 ≤ (180*999)^180 := by decide +kernel

private theorem bad_base : 500^500 < wt 774 113 500 387 := by decide +kernel

theorem small_mode (hn : 12698 ≤ n) (hkn : k ≤ n) (hkm : 180*k ≤ 139*(n+1)) :
    (n+1)*wt 278 41 n k < 180^n := by
  have bound : wt 278 41 n k * 1000^n ≤ 7 * (180*999)^n := by
    apply (Nat.pow_le_pow_iff_left (n:=180) (by decide)).mp
    rw [mul_pow,mul_pow]
    have w := wt_slack (a:=278) (b:=41) (z:=7) (p:=139) (q:=180)
      (by decide) (by decide) (by decide) hkn (by decide) (by omega)
    calc
      _ ≤ (7^180 * wt 278 41 180 139 ^ n) * (1000^n)^180 :=
        Nat.mul_le_mul_right _ w
      _ = 7^180 * (wt 278 41 180 139 * 1000^180)^n := by
        rw [mul_pow,← pow_mul 1000, ← pow_mul 1000, mul_comm n 180, mul_assoc]
      _ ≤ 7^180 * ((180*999)^180)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left good_base n)
      _ = _ := by rw [← pow_mul,← pow_mul,mul_comm n 180]
  apply Nat.lt_of_mul_lt_mul_right (a:=1000^n)
  calc
    _ ≤ (n+1)*(7*(180*999)^n) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ bound
    _ = 180^n * (7*(n+1)*999^n) := by rw [mul_pow];ring
    _ < 180^n * 1000^n := Nat.mul_lt_mul_of_pos_left (decay hn) (by positivity)

set_option exponentiation.threshold 1024 in
theorem large_mode (hn : 0 < n) (hkn : k ≤ n) (hkm : 387*n ≤ 500*k) :
    500^n < wt 774 113 n k := by
  by_contra! he
  have le := Nat.pow_le_pow_left he 500
  rw [wt_pow,← pow_mul,mul_comm n 500,pow_mul] at le
  have h := Nat.pow_lt_pow_left bad_base hn.ne'
  rw [wt_pow,mul_comm 500 n] at h
  have h' := wt_mono (a:=774) (b:=113) (k:=387*n) (j:=k*500) (n:=n*500)
    (by decide) (by omega) (Nat.mul_le_mul_right _ hkn)
  rw [mul_comm 500 n] at le
  exact (not_le_of_gt h) (h'.trans le)


theorem qualify (hn : 12698 ≤ n) (hr : 250*d ≤ 193*(n+2)) :
    d ≤ n ∧ 2^d ≤ G n d := by
  obtain ⟨k,hkn,h1,h2,h3⟩ := mode (a:=139) (b:=41) (by decide) (by decide) n
  have hdk : d ≤ k := by omega
  have hsmall := small_mode hn hkn (by omega)
  have hwe : wt 278 41 n k = wt 139 41 n k * 2^k := by
    unfold wt
    rw [show (278:ℕ)=139*2 by decide,mul_pow]
    ring
  have hk : 2^k ≤ n.choose k := by
    by_contra! hbad
    have hnw := Nat.mul_le_mul_left (n+1)
      (Nat.mul_le_mul_left (wt 139 41 n k) hbad.le)
    rw [← hwe] at hnw
    exact (not_le_of_gt hsmall) (h3.trans hnw)
  refine ⟨hdk.trans hkn,(Nat.pow_le_pow_right (by decide : 0<2) hdk).trans (hk.trans ?_)⟩
  exact single_le_sum (f:=fun i => n.choose i) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr ⟨hdk,hkn⟩)

theorem reject (hn : 0 < n) (hd : d ≤ n) (hr : 387*n ≤ 500*d) :
    G n d < 2^d := by
  have hf := large_mode hn hd hr
  have hwt : wt 774 113 n d = wt 387 113 n d * 2^d := by
    unfold wt
    rw [show (774:ℕ)=387*2 by decide,mul_pow];ring
  rw [hwt] at hf
  have htail := weighted_tail (a:=387) (b:=113) (by decide) n d
  exact Nat.lt_of_mul_lt_mul_left (htail.trans_lt hf)

theorem threshold_min (hd : d ≤ n) (h : 2^d ≤ G n d) : threshold d ≤ n :=
  Nat.find_min' (show ∃ m, d ≤ m ∧ 2^d ≤ G m d from ⟨_,leaf_bound (embeds_double d)⟩)
    ⟨hd,h⟩

theorem location (hd : 12700 ≤ d) :
    193*(threshold d+1) < 250*d ∧ 500*d < 387*(threshold d+1) ∧
      16384 ≤ threshold d+1 := by
  obtain ⟨hle,ht⟩ := threshold_spec d
  have high : 500*d < 387*threshold d := by
    by_contra! h
    exact (not_le_of_gt (reject (by omega) hle h)) ht
  refine ⟨?_,by omega,by omega⟩
  by_contra! hl
  obtain ⟨h1,h2⟩ := qualify (n:=threshold d-1) (d:=d) (by omega) (by omega)
  have k := threshold_min h1 h2
  omega


theorem tail_split (hd : d ≤ n) : G n d = n.choose d + G n (d+1) := by
  have eq : Icc d n = insert d (Icc (d+1) n) := by
    ext i
    rw [mem_Icc,mem_insert,mem_Icc];omega
  unfold G
  rw [eq,sum_insert (by simp)]

theorem upper_step (hr : 193*n ≤ 250*d) :
    193*n.choose (d+1) ≤ 57*n.choose d := by
  have h : 193*(n-d) ≤ 57*(d+1) := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
  rw [mul_assoc,Nat.choose_succ_right_eq]
  have e := Nat.mul_le_mul_left (n.choose d) h
  linarith only [e]

theorem upper_tail (hdn : d ≤ n) (hr : 193*n ≤ 250*d) :
    136*G n d ≤ 193*n.choose d := by
  induction hdn using Nat.decreasingInduction with
  | self =>
    simp [G]
  | of_succ d hd ih =>
    have h := ih (by omega)
    have m := upper_step hr
    rw [tail_split (Nat.le_of_lt hd)]
    omega

theorem unit_bound (hd : 12700 ≤ d) :
    250*2^d < 81*(threshold d+1).choose d := by
  obtain ⟨le,ct⟩ := threshold_spec d
  have hl := (location hd).1
  have u := (Nat.mul_le_mul_left 136 ct).trans (upper_tail le (by omega))
  let n := threshold d+1
  have hn : 0 < n := Nat.succ_pos _
  have step : n*193*(threshold d).choose d ≤ 193*(n-d)*n.choose d := by
    have h := Nat.choose_mul_succ_eq (threshold d) d
    change (threshold d).choose d*n = n.choose d*(n-d) at h
    exact le_of_eq (by
      calc
        _ = 193*((threshold d).choose d*n) := by ring
        _ = _ := by rw [h];ring)
  have ratio : 193*(n-d)*250 < 81*136*n := by unfold n; omega
  have small := Nat.mul_lt_mul_of_pos_right ratio
    (Nat.choose_pos (show d ≤ n by unfold n;omega))
  apply Nat.lt_of_mul_lt_mul_left (a:=136*n)
  have e := Nat.mul_le_mul_left n u
  change 136*n*(250*2^d) < 136*n*(81*n.choose d)
  linarith only [step,small,e]

theorem lower_step (hr : 29*(d+1) ≤ 100*(n-d)) :
    29*n.choose d ≤ 100*n.choose (d+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
  rw [mul_assoc,mul_assoc 100,Nat.choose_succ_right_eq]
  have e := Nat.mul_le_mul_left (n.choose d) hr
  linarith only [e]

theorem capacity {d n : ℕ} (hn : 16384 ≤ n) (h : 500*d < 387*n) :
    7*n.choose d < 5*G n d := by
  have valid : d+6 ≤ n := by omega
  have step (i : ℕ) (hi : i ≤ d+5) :
      29*n.choose i ≤ 100*n.choose (i+1) := lower_step (by omega)
  have c0 := step d (by omega)
  have c1 := step (d+1) (by omega)
  have c2 := step (d+2) (by omega)
  have c3 := step (d+3) (by omega)
  have c4 := step (d+4) (by omega)
  have c5 := step (d+5) (by omega)
  have cp := Nat.choose_pos (show d ≤ n by omega)
  have ct : n.choose (d+6) ≤ G n (d+6) := by
    rw [tail_split valid];omega
  rw [tail_split (show d ≤ n by omega),tail_split (show d+1 ≤ n by omega),
    tail_split (show d+2 ≤ n by omega),tail_split (show d+3 ≤ n by omega),
    tail_split (show d+4 ≤ n by omega),tail_split (show d+5 ≤ n by omega)]
  linarith only [c0,c1,c2,c3,c4,c5,cp,ct]

theorem bounds (hd : 12700 ≤ d) :
    let v := threshold d+1
    193*v < 250*d ∧ 500*d < 387*v ∧ 16384 ≤ v ∧
      250*2^d < 81*v.choose d ∧ 7*v.choose d < 5*G v d := by
  obtain ⟨a,b,c⟩ := location hd
  exact ⟨a,b,c,unit_bound hd,capacity c b⟩


/-- C1 in the notation of the manuscript. -/
theorem bounds_real (hd : 12700 ≤ d) :
    let v := threshold d+1
    (772:ℝ)/1000 < (d:ℝ)/v ∧ (d:ℝ)/v < (774:ℝ)/1000 ∧ 16384 ≤ v ∧
      (2:ℝ)^d/(v.choose d : ℝ) < 324/1000 ∧ (14:ℝ)/10 < (G v d:ℝ)/(v.choose d : ℝ) := by
  let v := threshold d+1
  have hn : 0 < (v : ℝ) := by unfold v; positivity
  have hc : 0 < (v.choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (show d ≤ v from (threshold_spec d).1.trans (Nat.le_succ _))
  obtain ⟨lo,hi,nn,u,k⟩ := bounds hd
  have lo' : 193*(v:ℝ) < 250*(d:ℝ) := by exact_mod_cast lo
  have hi' : 500*(d:ℝ) < 387*(v:ℝ) := by exact_mod_cast hi
  have u' : 250*(2:ℝ)^d < 81*(v.choose d : ℝ) := by exact_mod_cast u
  have k' : 7*(v.choose d : ℝ) < 5*(G v d : ℝ) := by exact_mod_cast k
  refine ⟨(lt_div_iff₀ hn).mpr ?_,(div_lt_iff₀ hn).mpr ?_,nn,
    (div_lt_iff₀ hc).mpr ?_,(lt_div_iff₀ hc).mpr ?_⟩
  · linarith only [lo']
  · linarith only [hi']
  · linarith only [u']
  · linarith only [k']

end TreeAudit.Asymptotic

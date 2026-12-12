import TreeAudit.Asymptotic

/-! The dimension bracket needed by the middle band. -/
namespace TreeAudit.MiddleAsymptotic
open Finset
open TreeAudit.Asymptotic (wt wt_slack mode reject threshold_min)
variable {n k d : ℕ}

/-- Strong enough geometric decay to absorb the mode and its rounding error. -/
theorem decay (hn : 2448 ≤ n) : 7*(n+1)*1991^n < 2000^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = (7*(n+1+1)*1991)*1991^n := by ring
      _ ≤ (7*(n+1)*2000)*1991^n := Nat.mul_le_mul_right _ (by omega)
      _ = 7*(n+1)*1991^n * 2000 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

private theorem good_base :
    wt 94 14 61 47 * 2000^61 ≤ (61*1991)^61 := by decide +kernel

theorem small_mode (hn : 2448 ≤ n) (hkn : k ≤ n) (hkm : 61*k ≤ 47*(n+1)) :
    (n+1)*wt 94 14 n k < 61^n := by
  have bound : wt 94 14 n k * 2000^n ≤ 7 * (61*1991)^n := by
    apply (Nat.pow_le_pow_iff_left (n:=61) (by decide)).mp
    rw [mul_pow,mul_pow]
    have w := wt_slack (a:=94) (b:=14) (z:=7) (p:=47) (q:=61)
      (by decide) (by decide) (by decide) hkn (by decide) (by omega)
    calc
      _ ≤ (7^61 * wt 94 14 61 47 ^ n) * (2000^n)^61 :=
        Nat.mul_le_mul_right _ w
      _ = 7^61 * (wt 94 14 61 47 * 2000^61)^n := by
        rw [mul_pow,← pow_mul 2000, ← pow_mul 2000, mul_comm n 61, mul_assoc]
      _ ≤ 7^61 * ((61*1991)^61)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left good_base n)
      _ = _ := by rw [← pow_mul,← pow_mul,mul_comm n 61]
  apply Nat.lt_of_mul_lt_mul_right (a:=2000^n)
  calc
    _ ≤ (n+1)*(7*(61*1991)^n) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ bound
    _ = 61^n * (7*(n+1)*1991^n) := by rw [mul_pow];ring
    _ < 61^n * 2000^n := Nat.mul_lt_mul_of_pos_left (decay hn) (by positivity)

theorem qualify (hn : 2448 ≤ n) (hr : 100*d ≤ 77*(n+2)) :
    d ≤ n ∧ 2^d ≤ G n d := by
  obtain ⟨k,hkn,h1,h2,h3⟩ := mode (a:=47) (b:=14) (by decide) (by decide) n
  have hdk : d ≤ k := by omega
  have hsmall := small_mode hn hkn (by omega)
  have hwe : wt 94 14 n k = wt 47 14 n k * 2^k := by
    unfold wt
    rw [show (94:ℕ)=47*2 by decide,mul_pow]
    ring
  have hk : 2^k ≤ n.choose k := by
    by_contra! hbad
    have hnw := Nat.mul_le_mul_left (n+1)
      (Nat.mul_le_mul_left (wt 47 14 n k) hbad.le)
    rw [← hwe] at hnw
    exact (not_le_of_gt hsmall) (h3.trans hnw)
  refine ⟨hdk.trans hkn,(Nat.pow_le_pow_right (by decide : 0<2) hdk).trans (hk.trans ?_)⟩
  exact single_le_sum (f:=fun i => n.choose i) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr ⟨hdk,hkn⟩)

theorem location (hd : 1900 ≤ d) :
    77*(threshold d+1) < 100*d ∧ 500*d < 387*(threshold d+1) ∧
      2450 ≤ threshold d+1 := by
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

theorem upper_step (hr : 77*n ≤ 100*d) :
    77*n.choose (d+1) ≤ 23*n.choose d := by
  have h : 77*(n-d) ≤ 23*(d+1) := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
  rw [mul_assoc,Nat.choose_succ_right_eq]
  have e := Nat.mul_le_mul_left (n.choose d) h
  linarith only [e]

theorem upper_tail (hdn : d ≤ n) (hr : 77*n ≤ 100*d) :
    54*G n d ≤ 77*n.choose d := by
  induction hdn using Nat.decreasingInduction with
  | self =>
    simp [G]
  | of_succ d hd ih =>
    have h := ih (by omega)
    have m := upper_step hr
    rw [tail_split (Nat.le_of_lt hd)]
    omega

theorem unit_bound (hd : 1900 ≤ d) :
    250*2^d < 82*(threshold d+1).choose d := by
  obtain ⟨le,ct⟩ := threshold_spec d
  have hl := (location hd).1
  have u := (Nat.mul_le_mul_left 54 ct).trans (upper_tail le (by omega))
  let n := threshold d+1
  have hn : 0 < n := Nat.succ_pos _
  have step : n*77*(threshold d).choose d ≤ 77*(n-d)*n.choose d := by
    have h := Nat.choose_mul_succ_eq (threshold d) d
    change (threshold d).choose d*n = n.choose d*(n-d) at h
    exact le_of_eq (by
      calc
        _ = 77*((threshold d).choose d*n) := by ring
        _ = _ := by rw [h];ring)
  have ratio : 77*(n-d)*250 < 82*54*n := by unfold n; omega
  have small := Nat.mul_lt_mul_of_pos_right ratio
    (Nat.choose_pos (show d ≤ n by unfold n;omega))
  apply Nat.lt_of_mul_lt_mul_left (a:=54*n)
  have e := Nat.mul_le_mul_left n u
  change 54*n*(250*2^d) < 54*n*(82*n.choose d)
  linarith only [step,small,e]

theorem lower_step (hr : 36*(d+1) ≤ 125*(n-d)) :
    36*n.choose d ≤ 125*n.choose (d+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
  rw [mul_assoc,mul_assoc 125,Nat.choose_succ_right_eq]
  have e := Nat.mul_le_mul_left (n.choose d) hr
  linarith only [e]

theorem capacity {d n : ℕ} (hn : 2450 ≤ n) (h : 500*d < 387*n) :
    7*n.choose d < 5*G n d := by
  have valid : d+6 ≤ n := by omega
  have step (i : ℕ) (hi : i ≤ d+5) :
      36*n.choose i ≤ 125*n.choose (i+1) := lower_step (by omega)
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

theorem bounds (hd : 1900 ≤ d) :
    let v := threshold d+1
    77*v < 100*d ∧ 500*d < 387*v ∧ 2450 ≤ v ∧
      250*2^d < 82*v.choose d ∧ 7*v.choose d < 5*G v d := by
  obtain ⟨a,b,c⟩ := location hd
  exact ⟨a,b,c,unit_bound hd,capacity c b⟩


/-- C1 in the notation of the manuscript. -/
theorem bounds_real (hd : 1900 ≤ d) :
    let v := threshold d+1
    (770:ℝ)/1000 < (d:ℝ)/v ∧ (d:ℝ)/v < (774:ℝ)/1000 ∧ 2450 ≤ v ∧
      (2:ℝ)^d/(v.choose d : ℝ) < 328/1000 ∧ (14:ℝ)/10 < (G v d:ℝ)/(v.choose d : ℝ) := by
  let v := threshold d+1
  have hn : 0 < (v : ℝ) := by unfold v; positivity
  have hc : 0 < (v.choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (show d ≤ v from (threshold_spec d).1.trans (Nat.le_succ _))
  obtain ⟨lo,hi,nn,u,k⟩ := bounds hd
  have lo' : 77*(v:ℝ) < 100*(d:ℝ) := by exact_mod_cast lo
  have hi' : 500*(d:ℝ) < 387*(v:ℝ) := by exact_mod_cast hi
  have u' : 250*(2:ℝ)^d < 82*(v.choose d : ℝ) := by exact_mod_cast u
  have k' : 7*(v.choose d : ℝ) < 5*(G v d : ℝ) := by exact_mod_cast k
  refine ⟨(lt_div_iff₀ hn).mpr ?_,(div_lt_iff₀ hn).mpr ?_,nn,
    (div_lt_iff₀ hc).mpr ?_,(lt_div_iff₀ hc).mpr ?_⟩
  · linarith only [lo']
  · linarith only [hi']
  · linarith only [u']
  · linarith only [k']

theorem dimensions (hd : 1900 ≤ d) (hd' : d ≤ 12699) :
    2450 ≤ threshold d+1 ∧ threshold d+1 ≤ 16500 := by
  obtain ⟨lo,_,sz⟩ := location hd
  omega

end TreeAudit.MiddleAsymptotic

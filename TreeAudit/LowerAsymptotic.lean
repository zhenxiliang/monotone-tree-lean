import TreeAudit.Asymptotic

/-! The dimension bracket needed by the middle band. -/
namespace TreeAudit.LowerAsymptotic
open Finset
open TreeAudit.Asymptotic (wt wt_slack mode reject threshold_min)
variable {n k d : ℕ}

/-- Strong enough geometric decay to absorb the mode and its rounding error. -/
theorem decay (hn : 1298 ≤ n) : 7*(n+1)*397^n < 400^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = (7*(n+1+1)*397)*397^n := by ring
      _ ≤ (7*(n+1)*400)*397^n := Nat.mul_le_mul_right _ (by omega)
      _ = 7*(n+1)*397^n * 400 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

private theorem good_base :
    wt 206 31 134 103 * 400^134 ≤ (134*397)^134 := by decide +kernel

theorem small_mode (hn : 1298 ≤ n) (hkn : k ≤ n) (hkm : 134*k ≤ 103*(n+1)) :
    (n+1)*wt 206 31 n k < 134^n := by
  have bound : wt 206 31 n k * 400^n ≤ 7 * (134*397)^n := by
    apply (Nat.pow_le_pow_iff_left (n:=134) (by decide)).mp
    rw [mul_pow,mul_pow]
    have w := wt_slack (a:=206) (b:=31) (z:=7) (p:=103) (q:=134)
      (by decide) (by decide) (by decide) hkn (by decide) (by omega)
    calc
      _ ≤ (7^134 * wt 206 31 134 103 ^ n) * (400^n)^134 :=
        Nat.mul_le_mul_right _ w
      _ = 7^134 * (wt 206 31 134 103 * 400^134)^n := by
        rw [mul_pow,← pow_mul 400, ← pow_mul 400, mul_comm n 134, mul_assoc]
      _ ≤ 7^134 * ((134*397)^134)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left good_base n)
      _ = _ := by rw [← pow_mul,← pow_mul,mul_comm n 134]
  apply Nat.lt_of_mul_lt_mul_right (a:=400^n)
  calc
    _ ≤ (n+1)*(7*(134*397)^n) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ bound
    _ = 134^n * (7*(n+1)*397^n) := by rw [mul_pow];ring
    _ < 134^n * 400^n := Nat.mul_lt_mul_of_pos_left (decay hn) (by positivity)

theorem qualify (hn : 1298 ≤ n) (hr : 125*d ≤ 96*(n+2)) :
    d ≤ n ∧ 2^d ≤ G n d := by
  obtain ⟨k,hkn,h1,h2,h3⟩ := mode (a:=103) (b:=31) (by decide) (by decide) n
  have hdk : d ≤ k := by omega
  have hsmall := small_mode hn hkn (by omega)
  have hwe : wt 206 31 n k = wt 103 31 n k * 2^k := by
    unfold wt
    rw [show (206:ℕ)=103*2 by decide,mul_pow]
    ring
  have hk : 2^k ≤ n.choose k := by
    by_contra! hbad
    have hnw := Nat.mul_le_mul_left (n+1)
      (Nat.mul_le_mul_left (wt 103 31 n k) hbad.le)
    rw [← hwe] at hnw
    exact (not_le_of_gt hsmall) (h3.trans hnw)
  refine ⟨hdk.trans hkn,(Nat.pow_le_pow_right (by decide : 0<2) hdk).trans (hk.trans ?_)⟩
  exact single_le_sum (f:=fun i => n.choose i) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr ⟨hdk,hkn⟩)

theorem location (hd : 1010 ≤ d) :
    96*(threshold d+1) < 125*d ∧ 500*d < 387*(threshold d+1) ∧
      1300 ≤ threshold d+1 := by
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

theorem upper_step (hr : 96*n ≤ 125*d) :
    96*n.choose (d+1) ≤ 29*n.choose d := by
  have h : 96*(n-d) ≤ 29*(d+1) := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
  rw [mul_assoc,Nat.choose_succ_right_eq]
  have e := Nat.mul_le_mul_left (n.choose d) h
  linarith only [e]

theorem upper_tail (hdn : d ≤ n) (hr : 96*n ≤ 125*d) :
    67*G n d ≤ 96*n.choose d := by
  induction hdn using Nat.decreasingInduction with
  | self =>
    simp [G]
  | of_succ d hd ih =>
    have h := ih (by omega)
    have m := upper_step hr
    rw [tail_split (Nat.le_of_lt hd)]
    omega

theorem unit_bound (hd : 1010 ≤ d) :
    1000*2^d < 333*(threshold d+1).choose d := by
  obtain ⟨le,ct⟩ := threshold_spec d
  have hl := (location hd).1
  have u := (Nat.mul_le_mul_left 67 ct).trans (upper_tail le (by omega))
  let n := threshold d+1
  have hn : 0 < n := Nat.succ_pos _
  have step : n*96*(threshold d).choose d ≤ 96*(n-d)*n.choose d := by
    have h := Nat.choose_mul_succ_eq (threshold d) d
    change (threshold d).choose d*n = n.choose d*(n-d) at h
    exact le_of_eq (by
      calc
        _ = 96*((threshold d).choose d*n) := by ring
        _ = _ := by rw [h];ring)
  have ratio : 96*(n-d)*1000 < 333*67*n := by unfold n; omega
  have small := Nat.mul_lt_mul_of_pos_right ratio
    (Nat.choose_pos (show d ≤ n by unfold n;omega))
  apply Nat.lt_of_mul_lt_mul_left (a:=67*n)
  have e := Nat.mul_le_mul_left n u
  change 67*n*(1000*2^d) < 67*n*(333*n.choose d)
  linarith only [step,small,e]

theorem lower_step {k a b : ℕ} (hr : a*(k+1) ≤ b*(n-k)) :
    a*n.choose k ≤ b*n.choose (k+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  rw [mul_assoc,mul_assoc b,Nat.choose_succ_right_eq]
  have e := Nat.mul_le_mul_left (n.choose k) hr
  linarith only [e]

theorem capacity {d n : ℕ} (hn : 1300 ≤ n) (h : 500*d < 387*n) :
    7*n.choose d < 5*G n d := by
  have valid : d+6 ≤ n := by omega
  have step (i : ℕ) (hi : i ≤ d+5) :
      57*n.choose i ≤ 200*n.choose (i+1) := lower_step (by omega)
  have c0 : 29*n.choose d ≤ 100*n.choose (d+1) := lower_step (by omega)
  have c1 : 29*n.choose (d+1) ≤ 100*n.choose (d+1+1) := lower_step (by omega)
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

theorem bounds (hd : 1010 ≤ d) :
    let v := threshold d+1
    96*v < 125*d ∧ 500*d < 387*v ∧ 1300 ≤ v ∧
      1000*2^d < 333*v.choose d ∧ 7*v.choose d < 5*G v d := by
  obtain ⟨a,b,c⟩ := location hd
  exact ⟨a,b,c,unit_bound hd,capacity c b⟩


/-- C1 in the notation of the manuscript. -/
theorem bounds_real (hd : 1010 ≤ d) :
    let v := threshold d+1
    (768:ℝ)/1000 < (d:ℝ)/v ∧ (d:ℝ)/v < (774:ℝ)/1000 ∧ 1300 ≤ v ∧
      (2:ℝ)^d/(v.choose d : ℝ) < 333/1000 ∧ (14:ℝ)/10 < (G v d:ℝ)/(v.choose d : ℝ) := by
  let v := threshold d+1
  have hn : 0 < (v : ℝ) := by unfold v; positivity
  have hc : 0 < (v.choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (show d ≤ v from (threshold_spec d).1.trans (Nat.le_succ _))
  obtain ⟨lo,hi,nn,u,k⟩ := bounds hd
  have lo' : 96*(v:ℝ) < 125*(d:ℝ) := by exact_mod_cast lo
  have hi' : 500*(d:ℝ) < 387*(v:ℝ) := by exact_mod_cast hi
  have u' : 1000*(2:ℝ)^d < 333*(v.choose d : ℝ) := by exact_mod_cast u
  have k' : 7*(v.choose d : ℝ) < 5*(G v d : ℝ) := by exact_mod_cast k
  refine ⟨(lt_div_iff₀ hn).mpr ?_,(div_lt_iff₀ hn).mpr ?_,nn,
    (div_lt_iff₀ hc).mpr ?_,(lt_div_iff₀ hc).mpr ?_⟩
  · linarith only [lo']
  · linarith only [hi']
  · linarith only [u']
  · linarith only [k']

theorem dimensions (hd : 1010 ≤ d) (hd' : d ≤ 1899) :
    1300 ≤ threshold d+1 ∧ threshold d+1 ≤ 2500 := by
  obtain ⟨lo,_,sz⟩ := location hd
  omega

end TreeAudit.LowerAsymptotic

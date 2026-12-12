import TreeAudit.Asymptotic

/-! The dimension bracket needed by the middle band. -/
namespace TreeAudit.CompactAsymptotic
open Finset
open TreeAudit.Asymptotic (wt wt_slack mode reject threshold_min)
variable {n k d : ℕ}

/-- Strong enough geometric decay to absorb the mode and its rounding error. -/
theorem decay (hn : 898 ≤ n) : 7*(n+1)*99^n < 100^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = (7*(n+1+1)*99)*99^n := by ring
      _ ≤ (7*(n+1)*100)*99^n := Nat.mul_le_mul_right _ (by omega)
      _ = 7*(n+1)*99^n * 100 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

private theorem good_base :
    wt 66 10 43 33 * 100^43 ≤ (43*99)^43 := by decide +kernel

theorem small_mode (hn : 898 ≤ n) (hkn : k ≤ n) (hkm : 43*k ≤ 33*(n+1)) :
    (n+1)*wt 66 10 n k < 43^n := by
  have bound : wt 66 10 n k * 100^n ≤ 7 * (43*99)^n := by
    apply (Nat.pow_le_pow_iff_left (n:=43) (by decide)).mp
    rw [mul_pow,mul_pow]
    have w := wt_slack (a:=66) (b:=10) (z:=7) (p:=33) (q:=43)
      (by decide) (by decide) (by decide) hkn (by decide) (by omega)
    calc
      _ ≤ (7^43 * wt 66 10 43 33 ^ n) * (100^n)^43 :=
        Nat.mul_le_mul_right _ w
      _ = 7^43 * (wt 66 10 43 33 * 100^43)^n := by
        rw [mul_pow,← pow_mul 100, ← pow_mul 100, mul_comm n 43, mul_assoc]
      _ ≤ 7^43 * ((43*99)^43)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left good_base n)
      _ = _ := by rw [← pow_mul,← pow_mul,mul_comm n 43]
  apply Nat.lt_of_mul_lt_mul_right (a:=100^n)
  calc
    _ ≤ (n+1)*(7*(43*99)^n) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ bound
    _ = 43^n * (7*(n+1)*99^n) := by rw [mul_pow];ring
    _ < 43^n * 100^n := Nat.mul_lt_mul_of_pos_left (decay hn) (by positivity)

theorem qualify (hn : 898 ≤ n) (hr : 2000*d ≤ 1533*(n+2)) :
    d ≤ n ∧ 2^d ≤ G n d := by
  obtain ⟨k,hkn,h1,h2,h3⟩ := mode (a:=33) (b:=10) (by decide) (by decide) n
  have hdk : d ≤ k := by omega
  have hsmall := small_mode hn hkn (by omega)
  have hwe : wt 66 10 n k = wt 33 10 n k * 2^k := by
    unfold wt
    rw [show (66:ℕ)=33*2 by decide,mul_pow]
    ring
  have hk : 2^k ≤ n.choose k := by
    by_contra! hbad
    have hnw := Nat.mul_le_mul_left (n+1)
      (Nat.mul_le_mul_left (wt 33 10 n k) hbad.le)
    rw [← hwe] at hnw
    exact (not_le_of_gt hsmall) (h3.trans hnw)
  refine ⟨hdk.trans hkn,(Nat.pow_le_pow_right (by decide : 0<2) hdk).trans (hk.trans ?_)⟩
  exact single_le_sum (f:=fun i => n.choose i) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr ⟨hdk,hkn⟩)

theorem location (hd : 700 ≤ d) :
    1533*(threshold d+1) < 2000*d ∧ 500*d < 387*(threshold d+1) ∧
      900 ≤ threshold d+1 := by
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

theorem upper_step (hr : 1533*n ≤ 2000*d) :
    1533*n.choose (d+1) ≤ 467*n.choose d := by
  have h : 1533*(n-d) ≤ 467*(d+1) := by omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
  rw [mul_assoc,Nat.choose_succ_right_eq]
  have e := Nat.mul_le_mul_left (n.choose d) h
  linarith only [e]

theorem upper_tail (hdn : d ≤ n) (hr : 1533*n ≤ 2000*d) :
    1066*G n d ≤ 1533*n.choose d := by
  induction hdn using Nat.decreasingInduction with
  | self =>
    simp [G]
  | of_succ d hd ih =>
    have h := ih (by omega)
    have m := upper_step hr
    rw [tail_split (Nat.le_of_lt hd)]
    omega

theorem unit_bound (hd : 700 ≤ d) :
    1000*2^d < 336*(threshold d+1).choose d := by
  obtain ⟨le,ct⟩ := threshold_spec d
  have hl := (location hd).1
  have u := (Nat.mul_le_mul_left 1066 ct).trans (upper_tail le (by omega))
  let n := threshold d+1
  have hn : 0 < n := Nat.succ_pos _
  have step : n*1533*(threshold d).choose d ≤ 1533*(n-d)*n.choose d := by
    have h := Nat.choose_mul_succ_eq (threshold d) d
    change (threshold d).choose d*n = n.choose d*(n-d) at h
    exact le_of_eq (by
      calc
        _ = 1533*((threshold d).choose d*n) := by ring
        _ = _ := by rw [h];ring)
  have ratio : 1533*(n-d)*1000 < 336*1066*n := by unfold n; omega
  have small := Nat.mul_lt_mul_of_pos_right ratio
    (Nat.choose_pos (show d ≤ n by unfold n;omega))
  apply Nat.lt_of_mul_lt_mul_left (a:=1066*n)
  have e := Nat.mul_le_mul_left n u
  change 1066*n*(1000*2^d) < 1066*n*(336*n.choose d)
  linarith only [step,small,e]

theorem lower_step {k a b : ℕ} (hr : a*(k+1) ≤ b*(n-k)) :
    a*n.choose k ≤ b*n.choose (k+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  rw [mul_assoc,mul_assoc b,Nat.choose_succ_right_eq]
  have e := Nat.mul_le_mul_left (n.choose k) hr
  linarith only [e]

theorem capacity {d n : ℕ} (hn : 900 ≤ n) (h : 500*d < 387*n) :
    7*n.choose d < 5*G n d := by
  have valid : d+6 ≤ n := by omega
  have step (i : ℕ) (hi : i ≤ d+5) :
      56*n.choose i ≤ 200*n.choose (i+1) := lower_step (by omega)
  have c0 : 289*n.choose d ≤ 1000*n.choose (d+1) := lower_step (by omega)
  have c1 : 289*n.choose (d+1) ≤ 1000*n.choose (d+1+1) := lower_step (by omega)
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

theorem bounds (hd : 700 ≤ d) :
    let v := threshold d+1
    1533*v < 2000*d ∧ 500*d < 387*v ∧ 900 ≤ v ∧
      1000*2^d < 336*v.choose d ∧ 7*v.choose d < 5*G v d := by
  obtain ⟨a,b,c⟩ := location hd
  exact ⟨a,b,c,unit_bound hd,capacity c b⟩


/-- C1 in the notation of the manuscript. -/
theorem bounds_real (hd : 700 ≤ d) :
    let v := threshold d+1
    (7665:ℝ)/10000 < (d:ℝ)/v ∧ (d:ℝ)/v < (774:ℝ)/1000 ∧ 900 ≤ v ∧
      (2:ℝ)^d/(v.choose d : ℝ) < 336/1000 ∧ (14:ℝ)/10 < (G v d:ℝ)/(v.choose d : ℝ) := by
  let v := threshold d+1
  have hn : 0 < (v : ℝ) := by unfold v; positivity
  have hc : 0 < (v.choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (show d ≤ v from (threshold_spec d).1.trans (Nat.le_succ _))
  obtain ⟨lo,hi,nn,u,k⟩ := bounds hd
  have lo' : 1533*(v:ℝ) < 2000*(d:ℝ) := by exact_mod_cast lo
  have hi' : 500*(d:ℝ) < 387*(v:ℝ) := by exact_mod_cast hi
  have u' : 1000*(2:ℝ)^d < 336*(v.choose d : ℝ) := by exact_mod_cast u
  have k' : 7*(v.choose d : ℝ) < 5*(G v d : ℝ) := by exact_mod_cast k
  refine ⟨(lt_div_iff₀ hn).mpr ?_,(div_lt_iff₀ hn).mpr ?_,nn,
    (div_lt_iff₀ hc).mpr ?_,(lt_div_iff₀ hc).mpr ?_⟩
  · linarith only [lo']
  · linarith only [hi']
  · linarith only [u']
  · linarith only [k']

theorem dimensions (hd : 700 ≤ d) (hd' : d ≤ 1009) :
    900 ≤ threshold d+1 ∧ threshold d+1 ≤ 1320 := by
  obtain ⟨lo,_,sz⟩ := location hd
  omega

end TreeAudit.CompactAsymptotic

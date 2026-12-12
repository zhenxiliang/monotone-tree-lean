import TreeAudit.LineBands

/-! C4–C5. Direct proof of the factorial correction by the inverse product.
Each single-step decrease can be charged linearly, avoiding logarithms. -/
namespace TreeAudit.LineEndpoint
open TreeAudit.LineBands
open Finset
noncomputable section

def corr (n d i : ℕ) : ℝ :=
  (d.choose i : ℝ) / (((d:ℝ)/n)^i * (n.choose i : ℝ))

def u (n t i : ℕ) : ℝ :=
  ((t+1-i:ℕ):ℝ) * 2^(t-i) / ((n-i).choose (t-i) : ℝ)

def M (n d i : ℕ) : ℝ := (2*((d:ℝ)/n))^i

def err (n j : ℕ) : ℝ := (1-P)/(P*n-j)

variable {d n i t j B : ℕ}

theorem corr_step (hd : i < d) (hdn : d ≤ n) :
    corr n d (i+1) = corr n d i * (((d:ℝ)-i) / (((d:ℝ)/n)*((n:ℝ)-i))) := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hi : (i:ℝ) < n := by exact_mod_cast (show i < n by omega)
  have aux (v : ℕ) (hv : i < v) :
      (v.choose (i+1):ℝ) = v.choose i * ((v:ℝ)-i) / ((i:ℝ)+1) := by
    apply (eq_div_iff (by positivity : (i:ℝ)+1≠0)).mpr
    rw [← Nat.cast_sub hv.le]
    exact_mod_cast Nat.choose_succ_right_eq v i
  have hb : 0 < (n.choose i:ℝ) := by exact_mod_cast Nat.choose_pos (show i ≤ n by omega)
  have hni := sub_pos.mpr hi
  unfold corr
  rw [aux d hd,aux n (by omega),pow_succ]
  field_simp
  ring

theorem err_pos (h : Safe n j B) : 0 < err n j := by
  have hh := h.j_real
  have hh' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := h.size;omega)
  unfold err P
  exact div_pos (by norm_num) (by linarith)

theorem correction_bounds (h : Safe n j B) (hp : P < (d:ℝ)/n) (hdn : d ≤ n)
    (hi : i ≤ j) :
    0 ≤ corr n d i ∧ corr n d i ≤ 1 ∧
      1 ≤ corr n d i + err n j * ∑ r ∈ range i, (r:ℝ) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := h.size;omega)
  have hp' := (lt_div_iff₀ hn).mp hp
  have hpn : (d:ℝ)/n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hdn)
  have hd0 : 0 < (d:ℝ) := by
    have ha : 0 < P := by norm_num [P]
    exact lt_trans (mul_pos ha hn) hp'
  have hj : (j:ℝ) < P*n := by
    have hx := h.j_real
    unfold P
    linarith
  induction i with
  | zero => simp [corr]
  | succ i ih =>
    obtain ⟨pos,cap,lower⟩ := ih (by omega)
    have hi' : (i:ℝ) < (j:ℝ) := by exact_mod_cast hi
    have hid := hi'.trans (hj.trans hp')
    have hin : (i:ℝ) < (n:ℝ) := hid.trans_le (by exact_mod_cast hdn)
    have p0 : 0 < (d:ℝ)/n := div_pos hd0 hn
    have w0 := mul_pos p0 (sub_pos.mpr hin)
    let w := ((d:ℝ)-i) / (((d:ℝ)/n)*((n:ℝ)-i))
    have hw0 : 0 < w := div_pos (sub_pos.mpr hid) w0
    have hw1 : w ≤ 1 := by
      apply (div_le_one w0).mpr
      rw [mul_sub,div_mul_cancel₀ _ hn.ne']
      have h := mul_le_mul_of_nonneg_right hpn (Nat.cast_nonneg i)
      linarith
    have hw2 : 1-w ≤ err n j * (i:ℝ) := by
      have hsub : P*n-j ≤ ((d:ℝ)/n)*((n:ℝ)-i) := by
        rw [mul_sub,div_mul_cancel₀ _ hn.ne']
        have h := mul_le_mul_of_nonneg_right hpn (Nat.cast_nonneg i)
        linarith
      calc
        _ = ((1-(d:ℝ)/n)*i)/(((d:ℝ)/n)*((n:ℝ)-i)) := by
          unfold w
          rw [sub_div' w0.ne',one_mul]
          congr 1
          rw [mul_sub,div_mul_cancel₀ _ hn.ne']
          ring
        _ ≤ ((1-P)*i)/(P*n-j) := by
          exact div_le_div₀
            (mul_nonneg (by unfold P;norm_num) (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_right (sub_le_sub_left hp.le 1) (Nat.cast_nonneg _))
            (sub_pos.mpr hj) hsub
        _ = _ := by rw [err,div_mul_eq_mul_div]
    rw [corr_step (by exact_mod_cast hid) hdn,sum_range_succ]
    refine ⟨mul_nonneg pos hw0.le, (mul_le_of_le_one_right pos hw1).trans cap,?_⟩
    change 1 ≤ corr n d i * w + err n j * ((∑ r ∈ range i, (r:ℝ)) + i)
    have m := mul_le_of_le_one_left (sub_nonneg.mpr hw1) cap
    linarith only [lower,hw2,m]

theorem corr_lower (h : Safe n j B) (hp : P < (d:ℝ)/n) (hdn : d ≤ n) :
    (1000:ℝ)/1300 < corr n d j := by
  have lo := (correction_bounds h hp hdn (le_refl j)).2.2
  have m : (∑ i ∈ range j, (i:ℝ))*2 = (j:ℝ)*(j-1) := by
    have hx : 1 ≤ j := by have := h.jmin;omega
    have z := congrArg (fun k : ℕ => (k:ℝ)) (sum_range_id_mul_two j)
    push_cast [hx] at z
    exact z
  have aux : err n j * (∑ i ∈ range j, (i:ℝ)) < (300:ℝ)/1300 := by
    have eq : err n j * (∑ i ∈ range j, (i:ℝ)) =
        (1-P)*j*((j:ℝ)-1)/(2*(P*n-j)) := by
      rw [show (∑ i ∈ range j, (i:ℝ)) = (j:ℝ)*(j-1)/2 by linarith only [m]]
      unfold err
      rw [div_mul_div_comm, mul_comm _ (2:ℝ), mul_assoc]
    exact eq.trans_lt h.square_error
  linarith

theorem L_bound (h : Safe n j B) (hp : P < (d:ℝ)/n) (hdn : d ≤ n) :
    1 / corr n d j < (1300:ℝ)/1000 := by
  have hc := corr_lower h hp hdn
  exact (one_div_lt (by linarith) (by norm_num)).mpr (by linarith)

theorem endpoint_identity (hjd : j < d) (hdn : d ≤ n) :
    M n d j * u n (d-1) j =
      ((2:ℝ)^d/n.choose d) * ((n:ℝ)-d+1) / 2 * (1 / corr n d j) := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have c0 (k t : ℕ) (h : k ≤ t) : 0 < (t.choose k : ℝ) := by exact_mod_cast Nat.choose_pos h
  have c1 := c0 j n (by omega)
  have c2 := c0 j d (by omega)
  have c3 := c0 d n hdn
  have c4 := c0 (d-1-j) (n-j) (by omega)
  have base : (n.choose d : ℝ)*d.choose j =
      (n.choose j : ℝ)*(n-j).choose (d-j) := by
    exact_mod_cast Nat.choose_mul hdn hjd.le
  have step : ((n-j).choose (d-j) : ℝ)*((d-j:ℕ):ℝ) =
      ((n-j).choose (d-1-j) : ℝ)*((n:ℝ)-d+1) := by
    have hx := Nat.choose_succ_right_eq (n-j) (d-1-j)
    rw [show d-1-j+1 = d-j by omega, show n-j-(d-1-j) = n-d+1 by omega] at hx
    rw [← Nat.cast_sub hdn, ← Nat.cast_add_one]
    exact_mod_cast hx
  have ident : (n.choose d : ℝ)*d.choose j*((d-j:ℕ):ℝ) =
      (n.choose j : ℝ)*((n-j).choose (d-1-j):ℝ)*((n:ℝ)-d+1) := by
    rw [base, mul_assoc, step, mul_assoc]
  have hp : (2:ℝ)^d = 2^j * 2^(d-1-j) * 2 := by
    rw [← pow_add,← pow_succ,show j+(d-1-j)+1=d by omega]
  unfold u M corr
  rw [show d-1+1-j = d-j by omega,mul_pow,hp]
  field_simp
  generalize (2:ℝ)^j = a
  generalize (2:ℝ)^(d-1-j) = b
  generalize (d:ℝ)^j = c
  generalize (n:ℝ)^j = e
  have hm := congrArg (fun x : ℝ => a*b*c*e*2*x) ident
  dsimp only at hm
  linarith only [hm]


theorem end_bound (h : Safe n j B) (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hdn : d ≤ n) (hR : (2:ℝ)^d/(n.choose d : ℝ) < 325/1000) :
    M n d j * u n (d-1) j < (494:ℝ)/10000*n := by
  have hn' : (650:ℝ) ≤ n := by exact_mod_cast hn
  have p' := (lt_div_iff₀ (show (0:ℝ) < n by linarith)).mp hp
  have hj := h.j_real
  unfold P at p'
  have hd : j < d := by exact_mod_cast (show (j:ℝ) < d by linarith)
  have hf : (d:ℝ) ≤ n := by exact_mod_cast hdn
  have hr : (0:ℝ) < (n:ℝ)-d+1 := by linarith
  have hc := corr_lower h hp hdn
  have hcorr : 0 < corr n d j := by linarith
  rw [endpoint_identity hd hdn]
  calc
    _ ≤ (325:ℝ)/1000*((n:ℝ)-d+1)/2 * (1/corr n d j) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hR.le hr.le) (by norm_num)) (by positivity)
    _ ≤ (325:ℝ)/1000*((n:ℝ)-d+1)/2 * (1300/1000) :=
      mul_le_mul_of_nonneg_left (L_bound h hp hdn).le (by positivity)
    _ < _ := by linarith

/-- Both elementary ratios underlying the two endpoint comparisons. -/
theorem back_eq (hj : j < t) (ht : t ≤ n) :
    u n (t-1) j * (2*((t+1-j:ℕ):ℝ)) = u n t j * ((n-t+1:ℕ):ℝ) := by
  have h1 : 0 < (((n-j).choose (t-1-j)):ℝ) :=
    by exact_mod_cast Nat.choose_pos (show t-1-j ≤ n-j by omega)
  have h2 : 0 < (((n-j).choose (t-j)):ℝ) :=
    by exact_mod_cast Nat.choose_pos (show t-j ≤ n-j by omega)
  have hx := Nat.choose_succ_right_eq (n-j) (t-1-j)
  rw [show t-1-j+1=t-j by omega,show n-j-(t-1-j)=n-t+1 by omega] at hx
  have hm : ((n-j).choose (t-j):ℝ)*((t-j:ℕ):ℝ) =
      ((n-j).choose (t-1-j):ℝ)*((n-t+1:ℕ):ℝ) := by exact_mod_cast hx
  rw [Nat.cast_add_one,Nat.cast_sub ht] at hm
  have hp : (2:ℝ)^(t-j) = 2^(t-1-j)*2 := by rw [← pow_succ,show t-1-j+1=t-j by omega]
  unfold u
  rw [show t-1+1-j=t-j by omega,hp]
  field_simp
  generalize (2:ℝ)^(t-1-j) = a
  have hz := congrArg (fun x : ℝ => a*((t+1-j:ℕ):ℝ)*2*x) hm
  dsimp only at hz
  linarith only [hz]

theorem rise_eq (hi : i < t) (ht : t ≤ n) :
    u n t (i+1) * (2*((t+1-i:ℕ):ℝ)) = u n t i * ((n-i:ℕ):ℝ) := by
  have h1 : 0 < (((n-(i+1)).choose (t-(i+1))):ℝ) :=
    by exact_mod_cast Nat.choose_pos (show t-(i+1) ≤ n-(i+1) by omega)
  have h2 : 0 < (((n-i).choose (t-i)):ℝ) :=
    by exact_mod_cast Nat.choose_pos (show t-i ≤ n-i by omega)
  have hx := Nat.succ_mul_choose_eq (n-(i+1)) (t-(i+1))
  rw [show (n-(i+1)).succ=n-i by omega, show (t-(i+1)).succ=t-i by omega] at hx
  have hm : ((n-i:ℕ):ℝ)*((n-(i+1)).choose (t-(i+1)) : ℝ) =
      ((n-i).choose (t-i):ℝ)*((t-i:ℕ):ℝ) := by exact_mod_cast hx
  have hp : (2:ℝ)^(t-i) = 2^(t-(i+1))*2 := by
    rw [← pow_succ,show t-(i+1)+1=t-i by omega]
  unfold u
  rw [show t+1-(i+1)=t-i by omega,hp]
  field_simp
  generalize (2:ℝ)^(t-(i+1)) = a
  have hz := congrArg (fun x : ℝ => a*((t+1-i:ℕ):ℝ)*2*x) hm
  dsimp only at hz
  linarith only [hz]


theorem back_bound (h : Safe n j B) (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hd : d ≤ t+8) (ht : t ≤ n) :
    u n (t-1) j ≤ 174/1000 * u n t j := by
  have hn' : (650:ℝ) ≤ n := by exact_mod_cast hn
  have p' := (lt_div_iff₀ (show (0:ℝ) < n by linarith)).mp hp
  have hj := h.j_real
  have hd' : (d:ℝ) ≤ (t:ℝ)+8 := by exact_mod_cast hd
  unfold P at p'
  have hlt : j < t := by exact_mod_cast (show (j:ℝ) < t by linarith)
  have hnum : ((n-t+1:ℕ):ℝ) ≤ 174/1000 * (2*((t+1-j:ℕ):ℝ)) := by
    rw [Nat.cast_add_one,Nat.cast_sub ht,Nat.cast_sub (show j ≤ t+1 by omega),Nat.cast_add_one]
    linarith
  have hden : 0 < ((t+1-j:ℕ):ℝ) :=
    by exact_mod_cast (show 0 < t+1-j by omega)
  apply le_of_mul_le_mul_right _ (show 0 < 2*((t+1-j:ℕ):ℝ) by positivity)
  rw [back_eq hlt ht]
  have hu : 0 ≤ u n t j := by unfold u;positivity
  linarith only [mul_le_mul_of_nonneg_left hnum hu]

theorem back_first (h : Safe n j B) (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hd : d ≤ t+1) (ht : t ≤ n) :
    u n (t-1) j ≤ 164/1000 * u n t j := by
  have hn' : (650:ℝ) ≤ n := by exact_mod_cast hn
  have p' := (lt_div_iff₀ (show (0:ℝ) < n by linarith)).mp hp
  have hj := h.j_real
  have hd' : (d:ℝ) ≤ (t:ℝ)+1 := by exact_mod_cast hd
  unfold P at p'
  have hlt : j < t := by exact_mod_cast (show (j:ℝ) < t by linarith)
  have hnum : ((n-t+1:ℕ):ℝ) ≤ 164/1000 * (2*((t+1-j:ℕ):ℝ)) := by
    rw [Nat.cast_add_one,Nat.cast_sub ht,Nat.cast_sub (show j ≤ t+1 by omega),Nat.cast_add_one]
    linarith
  have hden : 0 < ((t+1-j:ℕ):ℝ) :=
    by exact_mod_cast (show 0 < t+1-j by omega)
  apply le_of_mul_le_mul_right _ (show 0 < 2*((t+1-j:ℕ):ℝ) by positivity)
  rw [back_eq hlt ht]
  have hu : 0 ≤ u n t j := by unfold u;positivity
  linarith only [mul_le_mul_of_nonneg_left hnum hu]

theorem rise_bound (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hd : d ≤ t+9) (ht : t ≤ n) (hi : 1000*i ≤ 130*n) :
    u n t (i+1) ≤ 696/1000 * u n t i := by
  have hn' : (650:ℝ) ≤ n := by exact_mod_cast hn
  have p' := (lt_div_iff₀ (show (0:ℝ) < n by linarith)).mp hp
  have hi' : (1000:ℝ)*i ≤ 130*n := by exact_mod_cast hi
  have hd' : (d:ℝ) ≤ (t:ℝ)+9 := by exact_mod_cast hd
  unfold P at p'
  have hlt : i < t := by exact_mod_cast (show (i:ℝ) < t by linarith)
  have hnum : ((n-i:ℕ):ℝ) ≤ 696/1000 * (2*((t+1-i:ℕ):ℝ)) := by
    rw [Nat.cast_sub (show i ≤ n by omega),Nat.cast_sub (show i ≤ t+1 by omega),Nat.cast_add_one]
    linarith
  have hden : 0 < ((t+1-i:ℕ):ℝ) :=
    by exact_mod_cast (show 0 < t+1-i by omega)
  apply le_of_mul_le_mul_right _ (show 0 < 2*((t+1-i:ℕ):ℝ) by positivity)
  rw [rise_eq hlt ht]
  have hu : 0 ≤ u n t i := by unfold u;positivity
  linarith only [mul_le_mul_of_nonneg_left hnum hu]

theorem last_nine (h : Safe n j B) (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hdn : d ≤ n) (hR : (2:ℝ)^d/(n.choose d : ℝ) < 325/1000)
    (k : ℕ) (hk : k ≤ 8) :
    M n d j * u n (d-1-k) j < 494/10000*n * (174/1000)^k := by
  induction k with
  | zero => simpa only [Nat.sub_zero,pow_zero,mul_one] using end_bound h hn hp hdn hR
  | succ k ih =>
    have hp' := (lt_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))).mp hp
    have s := back_bound (t:=d-1-k) h hn hp (by omega) (by omega)
    rw [show d-1-(k+1)=d-1-k-1 by omega,pow_succ]
    have hm : 0 ≤ M n d j := by unfold M;positivity
    linarith only [mul_le_mul_of_nonneg_left s hm,ih (by omega)]

end
end TreeAudit.LineEndpoint

import TreeAudit.LinePathEnd

/-! C5, the deterministic sum in (24), before multiplication by group
length and the common amplification. -/
namespace TreeAudit.LinePathSum
open TreeAudit.LineBands TreeAudit.LineEndpoint TreeAudit.LinePathScale TreeAudit.LinePathEnd Finset
noncomputable section

def cap (n j B t i e : ℕ) : ℝ :=
  u n t i * min ((1+D j B/delta)*(1/rho)^(i-j))
    (min (H^(t-i+e)) (1+(1/P)^j/delta))

variable {n d t j B i k : ℕ}

theorem D_pos (j B : ℕ) : 0 ≤ D j B := by
  norm_num [D]

theorem cap_nonneg (n j B t i e : ℕ) : 0 ≤ cap n j B t i e := by
  have pd := D_pos j B
  unfold cap
  apply mul_nonneg (nonneg _ _ _)
  unfold delta P H rho
  exact le_min (by positivity) (le_min (by positivity) (by positivity))

theorem size_M (_hn : 650 ≤ n) (hp : P < (d:ℝ)/n) (j : ℕ) :
    0 < (2*P)^j ∧ (2*P)^j ≤ M n d j := by
  constructor
  · unfold P; positivity
  · exact pow_le_pow_left₀ (by norm_num [P]) (by linarith) _

theorem initial_numeric (h : Safe n j B) (hn : 650 ≤ n)
    (hp : P < (d:ℝ)/n) (hm : M n d j * u n t j < 494/10000*n*q^k) :
    u n t j * (1+D j B/delta) / (1-s/rho) < 24/1000 * q^k := by
  have pd := D_pos j B
  have hmd := h.start
  have hpos : 0 < 1-s/rho := by norm_num [s,rho]
  have hfac : 0 < (1 + D j B/delta)/(1-s/rho) := by
    exact div_pos (by unfold delta; positivity) hpos
  have hm0 := size_M hn hp j
  apply lt_of_mul_lt_mul_left _ hm0.1.le
  have hw := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm0.2 (nonneg n t j)) hm
  have hl := mul_lt_mul_of_pos_right hw hfac
  have hr := mul_lt_mul_of_pos_right hmd (show 0<q^k by unfold q; positivity)
  unfold s at *
  simp only [← mul_div_assoc, div_mul_eq_mul_div] at hl hr
  calc
    _ = (2*P)^j*u n t j*((1+D j B/delta)/(1-696/1000/rho)) := by ring
    _ < _ := by
      rw [mul_div_assoc,mul_div_assoc] at hl
      exact hl.trans (by
        convert hr using 1 <;> ring)

theorem initial_sum (h : Safe n j B) (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hd : d ≤ t+9) (ht : t ≤ n) (e : ℕ)
    (hm : M n d j * u n t j < 494/10000*n*q^k) :
    ∑ i ∈ Ico j (pivot n), cap n j B t i e < 24/1000 * q^k := by
  have u0 := nonneg n t j
  have pd := D_pos j B
  have ps : 0 ≤ s/rho := by norm_num [s,rho]
  have p1 : s/rho < 1 := by norm_num [s,rho]
  apply lt_of_le_of_lt _ (initial_numeric h hn hp hm)
  calc
    _ ≤ ∑ i ∈ Ico j (pivot n), u n t j*(1+D j B/delta)*(s/rho)^(i-j) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl,hh⟩ := mem_Ico.mp hi
      calc
        _ ≤ u n t i * ((1+D j B/delta)*(1/rho)^(i-j)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (nonneg _ _ _)
        _ ≤ u n t j*s^(i-j) * ((1+D j B/delta)*(1/rho)^(i-j)) :=
          mul_le_mul_of_nonneg_right (geometric hn hp hd ht hh.le hl)
            (by unfold rho delta; positivity)
        _ = _ := by rw [div_pow,div_pow,one_pow];ring
    _ ≤ _ := by
      rw [sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left,← mul_sum]
      have hsum : ∑ i ∈ range (pivot n-j), (s/rho)^i ≤ 1/(1-s/rho) := by
        simpa only [Nat.Ico_zero_eq_range,pow_zero] using
          geom_sum_Ico_le_of_lt_one ps p1 (m:=0) (n:=pivot n-j)
      simpa only [mul_one_div] using
        mul_le_mul_of_nonneg_left hsum
          (by unfold delta;positivity : 0 ≤ u n t j*(1+D j B/delta))

theorem global_cap (h : Safe n j B) (hn : 650 ≤ n) :
    1 + (1/P)^j/delta ≤ (8/100)*(n:ℝ)^2 := by
  have ls := h.cap_real
  have hn' : (650:ℝ) ≤ n := by exact_mod_cast hn
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤650) hn' 2
  unfold delta at *
  linarith only [ls,sq]

theorem middle_sum (h : Safe n j B) (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hd : d ≤ t+9) (ht : t ≤ n) (hg : Z*n ≤ (n:ℝ)-t) (e : ℕ)
    (hm : M n d j * u n t j < 494/10000*n*q^k) :
    ∑ i ∈ Ico (pivot n) (t-15), cap n j B t i e ≤ 1/20000 := by
  have hnum := initial_numeric h hn hp hm
  have up := nonneg n t j
  have dp := D_pos j B
  have ui : u n t j ≤ 1/10000 := by
    have pq : q^k ≤ 1 := pow_le_one₀ (by norm_num [q]) (by norm_num [q])
    have upn : (n:ℝ) ≤ 910 := by exact_mod_cast h.top
    have upper := mul_le_mul_of_nonneg_left pq (by positivity : 0 ≤ (494:ℝ)/10000*n)
    have low := mul_le_mul_of_nonneg_right (size_M hn hp j).2 up
    rw [h.fixed] at hm low ⊢
    unfold P at low
    linarith only [hm,low,upper,upn]
  have hlow := h.fits
  have hi : j ≤ pivot n ∧ 16 ≤ t := by
    have hr : 768*n < 1000*d := by
      have hnn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
      have hh := (lt_div_iff₀ hnn).mp hp
      unfold P at hh
      exact_mod_cast (show (768:ℝ)*n < 1000*d by linarith)
    unfold pivot;omega
  have bound (i : ℕ) (hit : i ∈ Ico (pivot n) (t-15)) :
      cap n j B t i e ≤ 1/20000/(n:ℝ) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hit
    have m := max_index hl (show i ≤ t-16 by omega) (Nat.sub_le _ _) ht
    have h1 : u n t (pivot n) ≤ 1/10000*s^(pivot n-j) :=
      (geometric hn hp hd ht (le_refl _) hi.1).trans
        (mul_le_mul_of_nonneg_right ui (by unfold s;positivity))
    have h2 : u n t (t-16) ≤ 17*(2/(Z*n))^16*20922789888000 := by
      convert terminal_u hn hg (by decide : 1≤16) hi.2 ht using 1; norm_num [Nat.factorial]
    have hm' : (8/100)*(n:ℝ)^3 * u n t i ≤ 1/20000 := by
      apply (mul_le_mul_of_nonneg_left (m.trans (max_le_max h1 h2)) (by positivity)).trans
      rw [mul_max_of_nonneg _ _ (by positivity)]
      exact max_le (left h hn).le (right hn).le
    have aux : cap n j B t i e ≤ u n t i * ((8/100)*(n:ℝ)^2) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
        ((min_le_right _ _).trans (global_cap h hn))) (nonneg _ _ _)
    refine aux.trans ((le_div_iff₀ (by exact_mod_cast (show 0<n by omega) : (0:ℝ)<n)).mpr ?_)
    linarith only [hm']
  have cn : (Ico (pivot n) (t-15)).card ≤ n := by rw [Nat.card_Ico];omega
  apply (sum_le_card_nsmul _ _ _ bound).trans
  rw [nsmul_eq_mul]
  have h0 : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cn) (by positivity)).trans
    (le_of_eq (mul_div_cancel₀ _ h0.ne'))


theorem terminal_sum (hn : 650 ≤ n) (ht : 16 ≤ t) (htn : t ≤ n)
    (hg : Z*n ≤ (n:ℝ)-t) (j B e : ℕ) :
    ∑ i ∈ Ico (t-15) (t-2), cap n j B t i e ≤ 110/1000000 * H^e := by
  calc
    _ ≤ ∑ i ∈ Ico (t-15) (t-2), price (t-i)*H^e := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      have h := term_price hn hg (by omega : 1≤t-i) (Nat.sub_le t i) htn e
      rw [Nat.sub_sub_self (show i ≤ t by omega)] at h
      exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
        (nonneg _ _ _)).trans h
    _ ≤ _ := by
      rw [← sum_mul, sum_Ico_reflect price _ (by omega : t-2 ≤ t+1)]
      rw [show t+1-(t-2)=3 by omega,show t+1-(t-15)=16 by omega]
      exact mul_le_mul_of_nonneg_right price_total.le (by unfold H;positivity)

/-- The central estimate, before shifting earlier targets to d−11. -/
theorem late_sum (h : Safe n j B) (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hd : d ≤ t+9) (ht : t ≤ n) (hg : Z*n ≤ (n:ℝ)-t) (e : ℕ)
    (hm : M n d j * u n t j < 494/10000*n*q^k) :
    ∑ i ∈ Ico j (t-2), cap n j B t i e <
      24/1000*q^k+1/20000+110/1000000*H^e := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hdp := (lt_div_iff₀ hn').mp hp
  unfold P at hdp
  have hr : 768*n < 1000*d := by
    exact_mod_cast (show (768:ℝ)*n < 1000*d by linarith)
  have hb := h.fits
  have hj : j ≤ pivot n := by unfold pivot;omega
  have hi : pivot n ≤ t-15 := by unfold pivot;omega
  rw [← sum_Ico_consecutive _ (hj.trans hi) (by omega : t-15 ≤ t-2),
      ← sum_Ico_consecutive _ hj hi]
  exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le
    (initial_sum h hn hp hd ht e hm) (middle_sum h hn hp hd ht hg e hm))
    (terminal_sum hn (by omega) ht hg j B e)

/-- The same total estimate for a specific late target t=d-1-k. -/
theorem last (h : Safe n j B) (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hdn : d ≤ n) (hg : Z*n ≤ (n:ℝ)-d)
    (hR : (2:ℝ)^d/(n.choose d:ℝ) < 325/1000) (e : ℕ) (hk : k ≤ 8) :
    ∑ i ∈ Ico j (d-1-k-2), cap n j B (d-1-k) i e <
      24/1000*q^k+1/20000+110/1000000*H^e := by
  have hm := last_nine h hn hp hdn hR k hk
  have ht : (((d-1-k:ℕ)):ℝ) ≤ d := by exact_mod_cast (show d-1-k ≤ d by omega)
  exact late_sum h hn hp (by omega) (by omega) (by linarith only [hg,ht]) e hm

/-- Translation (t,i) ↦ (t+a,i+a) keeps the lag and can only increase the cap. -/
theorem shift_cap (hi : i < t) (ht : t+a ≤ n) (j B e : ℕ) :
    cap n j B t i e ≤ cap n j B (t+a) (i+a) e := by
  have pd := D_pos j B
  have hs : t+a-(i+a) = t-i := by omega
  have hs' : t+a+1-(i+a) = t+1-i := by omega
  unfold cap u
  rw [hs,hs']
  have hcn : (0:ℝ) < ((n-(i+a)).choose (t-i):ℝ) :=
    by exact_mod_cast Nat.choose_pos (show t-i ≤ n-(i+a) by omega)
  apply mul_le_mul
  · exact div_le_div_of_nonneg_left (by positivity) hcn
      (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega)))
  · exact min_le_min (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 1/rho by norm_num [rho]) (show i-j ≤ i+a-j by omega))
      (by unfold delta;positivity)) le_rfl
  · unfold delta P H rho
    exact le_min (by positivity) (le_min (by positivity) (by positivity))
  · positivity

theorem shift_sum (_hp : 2 ≤ t) (hl : t ≤ k) (hn : k ≤ n) (B e : ℕ) :
    ∑ i ∈ Ico j (t-2), cap n j B t i e ≤ ∑ i ∈ Ico j (k-2), cap n j B k i e := by
  let a := k-t
  have hk : t+a=k := by unfold a;omega
  calc
    _ ≤ ∑ i ∈ Ico j (t-2), cap n j B k (a+i) e := by
      apply sum_le_sum
      intro i hi
      have hh := shift_cap (show i < t by have := mem_Ico.mp hi; omega) (show t+a ≤ n by omega) j B e
      rwa [hk,add_comm i a] at hh
    _ = ∑ i ∈ Ico (j+a) (k-2), cap n j B k i e := by
      simpa only [show t-2+a=k-2 by omega] using sum_Ico_add (fun i => cap n j B k i e) j (t-2) a
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => cap_nonneg _ _ _ _ _ _)
      exact Ico_subset_Ico (by omega) le_rfl

theorem early (h : Safe n j B) (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hdn : d ≤ n) (hg : Z*n ≤ (n:ℝ)-d)
    (hR : (2:ℝ)^d/(n.choose d:ℝ) < 325/1000) (hj : j ≤ t) (ht : t ≤ d-9) :
    ∑ i ∈ Ico j (t-2), cap n j B t i 0 < 17/100000 := by
  have h1 := last (k:=8) h hn hp hdn hg hR 0 le_rfl
  rw [show d-1-8=d-9 by omega] at h1
  exact (shift_sum (by have := h.jmin;omega : 2 ≤ t) ht (by omega : d-9 ≤ n) B 0).trans_lt
    (h1.trans_le (by norm_num [q,H]))

theorem grouped (h : Safe n j B) (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hdn : d ≤ n) (hg : Z*n ≤ (n:ℝ)-d)
    (hR : (2:ℝ)^d/(n.choose d:ℝ) < 325/1000) (hk : k ≤ 7) :
    ∑ i ∈ Ico j (d-1-k-2), cap n j B (d-1-k) i 1 < 19/100000 + 24/1000*q^k := by
  apply (last h hn hp hdn hg hR 1 (by omega : k ≤ 8)).trans_le
  rw [pow_one]; unfold H; linarith

theorem final (h : Safe n j B) (hn : 650 ≤ n) (hp : P < (d:ℝ)/n)
    (hdn : d ≤ n) (hg : Z*n ≤ (n:ℝ)-d)
    (hR : (2:ℝ)^d/(n.choose d:ℝ) < 325/1000) :
    ∑ i ∈ Ico j (d-1-2), cap n j B (d-1) i 0 < 2417/100000 := by
  have hl := last (k:=0) h hn hp hdn hg hR 0 (by decide)
  simpa only [Nat.sub_zero] using (hl.trans_le (by norm_num : (24:ℝ)/1000*q^0+
    1/20000+110/1000000*H^0 ≤ 2417/100000))

end
end TreeAudit.LinePathSum

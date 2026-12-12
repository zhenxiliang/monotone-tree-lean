import TreeAudit.SpectralFixed
import TreeAudit.MiddleScore

/-! A uniform upper bound on normalized prefix scores over a box of
dimensions. Integers store upper endpoints, rounded up at each step. -/
namespace TreeAudit.PackedScore
open Finset Prefix MiddleScore Swap SpectralFixed PsiFixed LogFixed
variable {n d j P U E l L a b Q : ℕ}

def hit (Q U E j : ℕ) : ℕ → ℕ
  | 0 => Q
  | a+1 => up (hit Q U E j a * (U*E-1000*(j+a))) (U*(E-(j+a)))

def smooth (Q P U E j l : ℕ) : ℕ → ℕ
  | 0 => Q
  | a+1 => up (l*P*hit Q U E j (a+1)+(a+1)*1000*smooth Q P U E j l a) (P*(l+a+1))

def budget (Q P U E j l : ℕ) (q : ℕ → ℕ) :=
  total (fun a => counts j q a * smooth Q P U E j l a * 1000^(j-a) * P^a) (j+1)

def test (Q P U E j l D : ℕ) (q : ℕ → ℕ) : Bool :=
  decide (1000*budget Q P U E j l q ≤ D*Q*scale j q*(2*P)^j)

noncomputable section

theorem factor (hU : U ≤ 1000) (hu : 1000*d ≤ U*n)
    (hb : b < d) (hd : d ≤ n) (he : n ≤ E) :
    ((d:ℝ)-b)/((n:ℝ)-b) ≤ (d:ℝ)/n * (((U*E-1000*b:ℕ):ℝ)/(U*(E-b:ℕ):ℕ)) := by
  have h1 : (1000:ℝ)*d ≤ U*n := by exact_mod_cast hu
  have h2 : (U:ℝ) ≤ 1000 := by exact_mod_cast hU
  have h3 : (n:ℝ) ≤ E := by exact_mod_cast he
  have h4 : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have h5 : (b:ℝ)<n := by exact_mod_cast (show b<n by omega)
  have up : (0:ℝ)<U := pos_of_mul_pos_left (by linarith only [h1,h4] : 0<(U:ℝ)*n)
    (Nat.cast_nonneg _)
  have en : 1000*b ≤ U*E :=
    (Nat.mul_le_mul_left _ hb.le).trans (hu.trans (Nat.mul_le_mul_left _ he))
  have np : (0:ℝ)<n := by linarith [Nat.cast_nonneg (α:=ℝ) b]
  have de := sub_pos.mpr (h5.trans_le h3)
  have dn := sub_pos.mpr h5
  rw [Nat.cast_sub en,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega : b≤E),Nat.cast_ofNat]
  rw [div_mul_div_comm,div_le_div_iff₀ dn (mul_pos np (mul_pos up de))]
  have h6 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (Nat.cast_nonneg b) de.le)
  have h7 := mul_nonneg (mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3))
    (mul_nonneg (Nat.cast_nonneg b) h4.le)
  linarith only [h6,h7]

theorem raw_step (ha : j+a < d) (hd : d ≤ n) :
    ((d-j).choose (a+1):ℝ)/((n-j).choose (a+1):ℝ) =
      (((d:ℝ)-(j+a:ℕ))/((n:ℝ)-(j+a:ℕ))) *
        (((d-j).choose a:ℝ)/((n-j).choose a:ℝ)) := by
  have c1 : (0:ℝ)<(n-j).choose a := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have c2 : (0:ℝ)<(n-j).choose (a+1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have c3 : (0:ℝ)<(n:ℝ)-(j+a:ℕ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  rw [div_mul_div_comm,div_eq_div_iff c2.ne' (mul_pos c3 c1).ne']
  rw [show (n:ℝ)-(j+a:ℕ)=((n-j:ℕ):ℝ)-a by rw [Nat.cast_sub (by omega),Nat.cast_add];ring,
      show (d:ℝ)-(j+a:ℕ)=((d-j:ℕ):ℝ)-a by rw [Nat.cast_sub (by omega),Nat.cast_add];ring,
      mul_comm _ ((n-j).choose a:ℝ),mul_comm _ ((d-j).choose a:ℝ),← choose_step,← choose_step]
  ring

theorem hit_bound (hq : 0 < Q) (hU : U ≤ 1000) (hu : 1000*d ≤ U*n)
    (ha : j+a ≤ d) (hd : d ≤ n) (he : n ≤ E) :
    ((d-j).choose a:ℝ)/((n-j).choose a:ℝ) ≤
      ((d:ℝ)/n)^a * ((hit Q U E j a:ℝ)/Q) := by
  have q0 : (0:ℝ)<Q := Nat.cast_pos.mpr hq
  induction a with
  | zero => simp [hit,q0.ne']
  | succ a ih =>
    have u0 : 0<U := by by_contra! h;rw [show U=0 by omega,zero_mul] at hu;omega
    have e0 : 0<E-(j+a) := by omega
    have step := factor hU hu (by omega : j+a<d) hd he
    rw [raw_step (by omega) hd,pow_succ']
    refine (mul_le_mul step (ih (by omega)) (by positivity) (by positivity)).trans ?_
    have rnd := up_real (hit Q U E j a * (U*E-1000*(j+a))) (Nat.mul_pos u0 e0)
    rw [Nat.cast_mul] at rnd
    rw [hit]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right rnd q0.le) (by positivity))
    exact le_of_eq (by ring)

theorem raw_le_score (n d j L a : ℕ) :
    ((d-j).choose a:ℝ)/((n-j).choose a:ℝ) ≤ score n d j L a := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := single_le_sum (s:=range (a+1))
    (f:=fun k => ((n-d).choose k:ℝ)*(d-j).choose (a-k)*coeff L k)
    (fun _ _ => mul_nonneg (by positivity) (coeff_pos _ _).le)
    (mem_range.mpr (by omega : 0<a+1))
  simpa [coeff] using h

theorem smooth_bound (hq : 0 < Q) (hU : U ≤ 1000) (hu : 1000*d ≤ U*n)
    (hp : P*n ≤ 1000*d) (p0 : 0<P) (hl : l ≤ L)
    (ha : j+a ≤ d) (hd : d ≤ n) (he : n ≤ E) :
    score n d j L a ≤ ((d:ℝ)/n)^a * ((smooth Q P U E j l a:ℝ)/Q) := by
  have q0 : (0:ℝ)<Q := Nat.cast_pos.mpr hq
  have p0' : (0:ℝ)<P := Nat.cast_pos.mpr p0
  induction a with
  | zero => simp [score,coeff,smooth,q0.ne']
  | succ a ih =>
    have n0 : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
    have ps : (P:ℝ)*n ≤ 1000*d := by exact_mod_cast hp
    have t : 1 ≤ (d:ℝ)/n*(1000/P) := by
      rw [div_mul_div_comm,one_le_div (by positivity)]
      linarith only [ps]
    have acc := score_step (by omega : j≤d) hd (by omega : a+1≤n-j) L
    rw [mul_div_assoc] at acc
    have aux : ((l:ℝ)+a+1) * score n d j L (a+1) ≤
        l*(((d-j).choose (a+1):ℝ)/((n-j).choose (a+1):ℝ)) +
        ((a:ℝ)+1)*score n d j L a := by
      have hh := mul_le_mul_of_nonneg_left (raw_le_score n d j L (a+1))
        (sub_nonneg.mpr (Nat.cast_le.mpr hl : (l:ℝ) ≤ L))
      linarith only [hh,acc]
    have raw := hit_bound hq hU hu ha hd he
    have prev := ih (by omega)
    have prev' := prev.trans (le_mul_of_one_le_left (by positivity) t)
    have m := aux.trans (add_le_add
      (mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left prev' (by positivity)))
    have rnd := up_real (l*P*hit Q U E j (a+1)+(a+1)*1000*smooth Q P U E j l a)
      (Nat.mul_pos p0 (by omega : 0<l+a+1))
    rw [smooth]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right rnd q0.le) (by positivity))
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < (l:ℝ)+a+1 by positivity)
    refine m.trans (le_of_eq ?_)
    rw [pow_succ]
    field_simp
    ring

theorem normalized {p : ℝ} (p0 : 0 < p) (hp : (P:ℝ) ≤ 1000*p)
    (P0 : 0 < P) (ha : a ≤ j) :
    p^a*(P:ℝ)^j ≤ p^j*(1000:ℝ)^(j-a)*P^a := by
  have step := pow_le_pow_left₀ (Nat.cast_nonneg _) hp (j-a)
  rw [show (P:ℝ)^j = (P:ℝ)^(j-a)*P^a by rw [←pow_add,Nat.sub_add_cancel ha]]
  have k := mul_le_mul_of_nonneg_left step (by positivity : 0≤p^a*(P:ℝ)^a)
  rw [mul_pow] at k
  rw [show p^j = p^a*p^(j-a) by rw [←pow_add,Nat.add_sub_of_le ha]]
  linarith only [k]

theorem certified {D : ℕ} (q : ℕ → ℕ) (hq : 0 < Q) (hU : U ≤ 1000)
    (hu : 1000*d ≤ U*n) (hp : P*n ≤ 1000*d) (p0 : 0<P) (hl : l ≤ L)
    (h0 : 0<d) (hj : 2*j ≤ d) (hd : d ≤ n) (he : n ≤ E)
    (good : test Q P U E j l D q = true) :
    spectral n d L (widths j q) ≤ (2*((d:ℝ)/n))^j * (D/1000:ℝ) := by
  have q0 : (0:ℝ)<Q := Nat.cast_pos.mpr hq
  have s0 : (0:ℝ)<scale j q := Nat.cast_pos.mpr (scale_pos j q)
  have P0 : (0:ℝ)<P := Nat.cast_pos.mpr p0
  have d0 : (0:ℝ)<d := Nat.cast_pos.mpr h0
  have n0 : (0:ℝ)<n := Nat.cast_pos.mpr (h0.trans_le hd)
  let p := (d:ℝ)/n
  have pos : 0 < p := div_pos d0 n0
  have lo : (P:ℝ) ≤ 1000*p := by
    unfold p
    rw [← mul_div_assoc,le_div_iff₀ n0]
    exact_mod_cast hp
  have cert : (1000:ℝ)*budget Q P U E j l q ≤ D*Q*(scale j q:ℝ)*(2*P:ℝ)^j := by
    exact_mod_cast of_decide_eq_true good
  rw [spectral_eq]
  apply le_of_mul_le_mul_right _ (show 0<(scale j q:ℝ)*Q*(P:ℝ)^j by positivity)
  calc
    _ ≤ p^j * budget Q P U E j l q := by
      rw [budget,total_eq,Nat.cast_sum,mul_sum,sum_mul]
      refine sum_le_sum fun a ha => ?_
      have aj := Nat.le_of_lt_succ (mem_range.mp ha)
      have bound := smooth_bound hq hU hu hp p0 hl (by omega : j+a≤d) hd he
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left bound (by positivity : 0≤(counts j q a:ℝ)/scale j q))
        (by positivity)).trans ?_
      have h := mul_le_mul_of_nonneg_left (normalized pos lo p0 aj)
        (by positivity : 0 ≤ (counts j q a:ℝ)*smooth Q P U E j l a)
      push_cast
      change _ * (p^a * _) * _ ≤ _
      rw [←mul_div_assoc,div_mul_div_comm, ← mul_assoc, div_mul_cancel₀ _ (mul_pos s0 q0).ne']
      linarith only [h]
    _ ≤ _ := by
      change _ ≤ (2*p)^j * ((D:ℝ)/1000)*_
      rw [mul_pow]
      rw [mul_pow] at cert
      linarith only [mul_le_mul_of_nonneg_left cert (pow_nonneg pos.le j)]

end
end TreeAudit.PackedScore

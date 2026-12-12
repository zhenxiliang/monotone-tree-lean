import TreeAudit.Asymptotic
import Mathlib.Tactic.NormNum

/-! The three prefix bands of C1 and C8. Bounds in this file are uniform,
not finite samples of the infinite sequence of intervals. -/
namespace TreeAudit.Bands
open Finset
noncomputable section

def P : ℝ := 193 / 250
def Z : ℝ := 113 / 500
def delta : ℝ := 3 / 20
def beta (B : ℕ) : ℝ := 1 + 57/(193*(B:ℝ))

def slots (j B : ℕ) : ℕ := ∑ i ∈ range j, min (2^(i+1)) B

/-- The normalized first-divergence expectation of C2, indexed from zero. -/
def D (j B : ℕ) : ℝ := (1/(2*P))^j +
  ∑ s ∈ range j, P * (1/(2*P))^(s+1) * (beta B)^(j-1-s)

theorem recurrence (j B : ℕ) :
    D (j+1) B = (1/(2*P)) * D j B + (beta B)^j / 2 := by
  unfold D
  rw [sum_range_succ',mul_add,mul_sum]
  simp only [Nat.add_sub_cancel,Nat.sub_zero, Nat.zero_add]
  have eq : ∀ s : ℕ, j - (s+1) = j-1-s := by intros;omega
  have hu : ∀ s : ℕ,
      P * (1/(2*P))^(s+1+1) * (beta B)^(j-(s+1)) =
      1/(2*P) * (P * (1/(2*P))^(s+1) * (beta B)^(j-1-s)) := by
    intro s; rw [eq,pow_succ]; ring
  simp_rw [hu]
  rw [pow_succ]
  unfold P
  ring

theorem bound_D {B : ℕ} (hb : 2 ≤ B) (j : ℕ) :
    (2*P*beta B-1)* D j B ≤ P*(beta B)^j := by
  induction j with
  | zero =>
    have hB : (2:ℝ) ≤ B := by exact_mod_cast hb
    have hp : 0 < (193:ℝ)*B := by linarith
    have hh : (57:ℝ)/(193*B) ≤ 57/(193*2) := by
      apply (div_le_div_iff₀ hp (by norm_num)).mpr
      linarith
    simp only [D,pow_zero,range_zero,sum_empty,add_zero,mul_one]
    unfold beta P; linarith
  | succ j ih =>
    rw [recurrence, pow_succ]
    have aux := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1/(2*P) by unfold P; norm_num)
    unfold P at *
    linarith only [aux]

theorem beta_one (B : ℕ) : 1 ≤ beta B := le_add_of_nonneg_right (by positivity)

/-- A doubling of B can pay for the next eighteen levels. -/
theorem beta_decreases {B j : ℕ} (hb : 2 ≤ B) (hj : 62 ≤ j) :
    (beta (2*B))^(j+18) ≤ (beta B)^j := by
  let z : ℝ := 57/(193*B)
  have hz : 0 ≤ z := by unfold z; positivity
  have hb' : 2 ≤ (B:ℝ) := by exact_mod_cast hb
  have hu : z ≤ 1 := (div_le_one (by linarith : (0:ℝ)<193*B)).mpr (by linarith)
  have hb2 : beta (2*B) = 1+z/2 := by
    unfold beta z
    push_cast
    ring
  have hstep : (beta (2*B))^3 ≤ (beta B)^2 := by
    rw [hb2]
    change (1+z/2)^3 ≤ (1+z)^2
    nlinarith only [hz,sq_nonneg z,mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hu)]
  have hlo := le_trans (by norm_num : (0:ℝ)≤1) (beta_one (2*B))
  have hlo' := le_trans (by norm_num : (0:ℝ)≤1) (beta_one B)
  apply (pow_le_pow_iff_left₀ (pow_nonneg hlo _) (pow_nonneg hlo' _) (by decide : (2:ℕ)≠0)).mp
  rw [← pow_mul, ← pow_mul]
  calc
    _ ≤ (beta (2*B))^(3*j) := pow_le_pow_right₀ (beta_one _) (by omega)
    _ = ((beta (2*B))^3)^j := pow_mul _ _ _
    _ ≤ ((beta B)^2)^j := pow_le_pow_left₀ (by positivity) hstep _
    _ = _ := by rw [← pow_mul,mul_comm 2 j]

theorem slots_le (j B : ℕ) : slots j B ≤ j*B := by
  simpa only [slots,card_range,smul_eq_mul] using
    sum_le_card_nsmul (range j) (fun k => min (2^(k+1)) B) B (fun _ _ => min_le_right _ _)

structure Safe (N j B : ℕ) : Prop where
  jmin : 40 ≤ j
  fits : 400*j ≤ N
  block : ∃ b : ℕ, 5 ≤ b ∧ B = 2^b
  step : 73500*slots j B < 5311*N
  factorial : 11571*j*(j-1)+1500*j < 1158*N
  cap : 250^j ≤ N^2 * 193^j
  binary : 2^j ≤ N^4
  size : D j B < 53/25
  start : (377:ℝ)/10000 * N * (1 + D j B / delta) / (1-(65:ℝ)/100/P) <
    (32:ℝ)/10000 * (2*P)^j


def low (a : ℕ) : ℕ := 262144 * 512^a
def depth (a : ℕ) : ℕ := 62 + 18*a
def width (a : ℕ) : ℕ := 64 * 2^a
def Start (N j : ℕ) (c : ℝ) : Prop :=
  (377:ℝ)/10000 * N * (1+c/delta)/(1-(65:ℝ)/100/P) < (32:ℝ)/10000*(2*P)^j

theorem low_next (a : ℕ) : low (a+1) = 512*low a := by unfold low;rw [pow_succ];ring
theorem depth_next (a : ℕ) : depth (a+1) = depth a+18 := by unfold depth;omega
theorem width_next (a : ℕ) : width (a+1) = 2*width a := by unfold width;rw [pow_succ];ring

structure TailSafe (N j B : ℕ) : Prop where
  large : 62 ≤ j
  bit : ∃ b : ℕ, 6 ≤ b ∧ B = 2^b
  fits : 400*j ≤ N
  step : 73500*(j*B) < 5311*N
  factorial : 11571*j*(j-1)+1500*j < 1158*N
  cap : 250^j ≤ N^2 * 193^j
  binary : 2^j ≤ N^4
  moment : (beta B)^j ≤ (beta 64)^62
  start : Start (512*N) j (53/25)

theorem init_tail : TailSafe 262144 62 64 := by
  constructor
  · decide
  · exact ⟨6,by decide,by decide⟩
  · decide
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · exact le_rfl
  · norm_num [Start,P,delta]

theorem advance {N j B : ℕ} (h : TailSafe N j B) :
    TailSafe (512*N) (j+18) (2*B) := by
  obtain ⟨b,hb,hbe⟩ := h.bit
  have hb2 : 2 ≤ B := by rw [hbe];exact Nat.le_trans (by decide : 2 ≤ 2^6) (Nat.pow_le_pow_right (by decide) hb)
  have hj := h.large
  have hf := h.fits
  constructor
  · omega
  · exact ⟨b+1,by omega, by rw [hbe,pow_succ,mul_comm]⟩
  · omega
  · have hcoef := Nat.mul_le_mul_right B (show 2*(j+18) ≤ 512*j by omega)
    have hh := h.step
    linarith only [hh,hcoef]
  · have hq := Nat.mul_le_mul (show j+18 ≤ 2*j by omega)
      (show j+18-1 ≤ 2*(j-1) by omega)
    have hn := Nat.mul_le_mul_left j (show 0 ≤ j-1 by omega)
    have hlin : 1500*(j+18) ≤ 512*(1500*j) := by omega
    have hh := h.factorial
    linarith only [hq,hn,hlin,hh]
  · rw [pow_add,pow_add 193,mul_pow]
    have hconst : 250^18 ≤ 512^2 * 193^18 := by decide +kernel
    exact (Nat.mul_le_mul h.cap hconst).trans (le_of_eq (by ring))
  · rw [pow_add,mul_pow]
    exact (Nat.mul_le_mul h.binary (show 2^18 ≤ 512^4 by decide)).trans (le_of_eq (by ring))
  · exact (beta_decreases hb2 hj).trans h.moment
  · have hs := h.start
    unfold Start at *
    rw [pow_add]
    push_cast at *
    have hg : (512:ℝ) < (2*P)^18 := by norm_num [P]
    have hp : 0 < (2*P)^j := by unfold P; positivity
    have hm := mul_lt_mul_of_pos_left hg hp
    calc
      _ = (512:ℝ)*(377/10000 * (512*N) * (1+53/25/delta)/(1-65/100/P)) := by ring
      _ < (512:ℝ)*(32/10000*(2*P)^j) := mul_lt_mul_of_pos_left hs (by norm_num)
      _ = (32:ℝ)/10000*((2*P)^j*512) := by ring
      _ < _ := mul_lt_mul_of_pos_left hm (by norm_num)

theorem tail (a : ℕ) : TailSafe (low a) (depth a) (width a) := by
  induction a with
  | zero => exact init_tail
  | succ a ih => rw [low_next,depth_next,width_next];exact advance ih


theorem limit_D {B j : ℕ} {u c : ℝ} (hb : 2 ≤ B) (_hp : 0 < c)
    (hpow : (beta B)^j ≤ u)
    (hm : P*u < (2*P*beta B-1)*c) : D j B < c := by
  have ho : 0 < 2*P*beta B-1 := by
    have := beta_one B
    unfold P
    linarith
  apply lt_of_mul_lt_mul_left _ ho.le
  exact (bound_D hb j).trans_lt ((mul_le_mul_of_nonneg_left hpow
    (by unfold P; norm_num : 0 ≤ P)).trans_lt hm)

theorem tail_D {N j B : ℕ} (h : TailSafe N j B) :
    D j B < 53/25 := by
  obtain ⟨b,hb,hbe⟩ := h.bit
  have hb2 : 2 ≤ B := by rw [hbe];exact Nat.le_trans (by decide : 2 ≤ 2^6) (Nat.pow_le_pow_right (by decide) hb)
  apply limit_D hb2 (by norm_num) h.moment
  have hm : P*(beta 64)^62 < (2*P-1)*(53/25) := by norm_num [P,beta]
  have hh := beta_one B
  unfold P at hm ⊢
  linarith

theorem start_shrink {n E j : ℕ} {c y : ℝ}
    (hn : n ≤ E) (hy : y ≤ c) (hc : 0 ≤ c) (h : Start E j c) :
    Start n j y := by
  unfold Start at *
  have hne : (n:ℝ) ≤ E := by exact_mod_cast hn
  have h0 : 0 < 1-65/100/P := by norm_num [P]
  apply lt_of_le_of_lt _ h
  apply div_le_div_of_nonneg_right _ h0.le
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right hy (by unfold delta; norm_num)))
      (by positivity : (0:ℝ)≤377/10000*n))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hne (by norm_num))
    (by unfold delta; positivity)

theorem widen {n N E j B : ℕ} {c : ℝ}
    (hn : N ≤ n) (he : n ≤ E) (hj : 40 ≤ j)
    (hfit : 400*j ≤ N) (hb : ∃ b : ℕ, 5 ≤ b ∧ B = 2^b)
    (hs : 73500*slots j B < 5311*N)
    (hf : 11571*j*(j-1)+1500*j < 1158*N)
    (hc1 : 250^j ≤ N^2 * 193^j) (hc2 : 2^j ≤ N^4)
    (hd : D j B < c) (hpos : 0 ≤ c) (hc : c ≤ 53/25)
    (hst : Start E j c) : Safe n j B := by
  refine ⟨hj,by omega,hb,by omega,by omega,
    hc1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)),
    hc2.trans (Nat.pow_le_pow_left hn _),hd.trans_le hc,?_⟩
  exact start_shrink he hd.le hpos hst

theorem tail_safe {N j B : ℕ} (h : TailSafe N j B) (hn : N ≤ n) (he : n ≤ 512*N) :
    Safe n j B := by
  obtain ⟨b,hb,hbe⟩ := h.bit
  exact widen hn he ((show 40 ≤ 62 by decide).trans h.large)
    h.fits ⟨b,by omega,hbe⟩
    ((Nat.mul_le_mul_left _ (slots_le j B)).trans_lt h.step)
    h.factorial h.cap h.binary (tail_D h) (by norm_num) le_rfl h.start

theorem base1 (hn : 16384 ≤ n) (he : n ≤ 32768) : Safe n 40 32 := by
  have hd : D 40 32 < 2 :=
    limit_D (by decide) (by norm_num) le_rfl (by norm_num [P,beta])
  apply widen hn he (by decide) (by decide) ⟨5,by decide,by decide⟩
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    hd (by norm_num) (by norm_num)
  norm_num [Start,P,delta]

theorem base2 (hn : 32768 ≤ n) (he : n ≤ 262144) : Safe n 46 32 := by
  have hd : D 46 32 < 53/25 :=
    limit_D (by decide) (by norm_num) le_rfl (by norm_num [P,beta])
  apply widen hn he (by decide) (by decide) ⟨5,by decide,by decide⟩
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    hd (by norm_num) le_rfl
  norm_num [Start,P,delta]

theorem exists_tail (hn : 262144 ≤ n) :
    ∃ a, low a ≤ n ∧ n < 512*low a := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨0,by decide,by decide⟩
  | succ n _ ih =>
    obtain ⟨a,ha,hb⟩ := ih
    rcases lt_or_ge (n+1) (512*low a) with h|h
    · exact ⟨a,by omega,h⟩
    · exact ⟨a+1,by rw [low_next];omega,by rw [low_next];omega⟩

theorem exists_safe (hn : 16384 ≤ n) : ∃ j B, Safe n j B := by
  rcases lt_or_ge n 32768 with h|h
  · exact ⟨40,32,base1 hn h.le⟩
  rcases lt_or_ge n 262144 with h'|h'
  · exact ⟨46,32,base2 h h'.le⟩
  obtain ⟨a,lo,hi⟩ := exists_tail h'
  exact ⟨_,_,tail_safe (tail a) lo hi.le⟩


variable {n j B : ℕ}

theorem Safe.slot_sum (h : Safe n j B) :
    ∃ b : ℕ, 5 ≤ b ∧ B = 2^b ∧
      (∑ i : Fin j, 2^min (i.val+1) b) = slots j B ∧ slots j B ≤ n := by
  obtain ⟨b,hb,hbe⟩ := h.block
  refine ⟨b,hb,hbe,?_,?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => 2^min (i+1) b) j,hbe]
    unfold slots
    apply sum_congr rfl;intro i _
    rcases le_total (i+1) b with hi|hi
    · rw [min_eq_left hi,min_eq_left (Nat.pow_le_pow_right (by decide : 0<2) hi)]
    · rw [min_eq_right hi,min_eq_right (Nat.pow_le_pow_right (by decide : 0<2) hi)]
  · have := h.step
    omega

theorem Safe.j_real (h : Safe n j B) : (j:ℝ) ≤ (25:ℝ)/10000 * n := by
  have : (400:ℝ)*j ≤ n := by exact_mod_cast h.fits
  linarith

theorem Safe.m_real (h : Safe n j B) :
    (slots j B : ℝ) / (Z*n) < 47/147 := by
  have hn : 0 < n := by have := h.step;omega
  have hf : (73500:ℝ)*slots j B < 5311*n := by exact_mod_cast h.step
  unfold Z
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

theorem Safe.H_bound (h : Safe n j B) :
    (1 - (slots j B : ℝ) / (Z*n))⁻¹ < 147/100 := by
  have pp := h.m_real
  rw [← one_div,div_lt_iff₀ (by linarith)];linarith

theorem Safe.square_error (h : Safe n j B) :
    (1-P) * j * ((j:ℝ) - 1) / (2*(P*n-j)) < 3/203 := by
  have hn : 0 < n := by have := h.step;omega
  have hj : 1 ≤ j := by have := h.jmin;omega
  have hs := h.j_real
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : (11571:ℝ)*j*((j-1:ℕ):ℝ)+1500*j < 1158*n := by exact_mod_cast h.factorial
  rw [Nat.cast_sub hj,Nat.cast_one] at e
  unfold P
  apply (div_lt_iff₀ (by linarith)).mpr
  linarith

theorem Safe.L_bound (h : Safe n j B) :
    (1 - (1-P)*j*((j:ℝ)-1)/(2*(P*n-j)))⁻¹ < 1015/1000 := by
  have hh := h.square_error
  rw [← one_div,div_lt_iff₀ (by linarith)];linarith

theorem Safe.cap_real (h : Safe n j B) : (1/P)^j ≤ (n:ℝ)^2 := by
  have z : (250:ℝ)^j ≤ (n:ℝ)^2 * (193:ℝ)^j := by exact_mod_cast h.cap
  rw [show 1/P=(250:ℝ)/193 by norm_num [P],div_pow]
  exact (div_le_iff₀ (by positivity)).mpr z

theorem Safe.start_real (h : Safe n j B) {p : ℝ} (hp : P ≤ p) :
    (377:ℝ)/10000 * n / (2*p)^j * ((1 + D j B / delta) / (1-(65:ℝ)/100/P)) <
      (32:ℝ)/10000 := by
  have p0 : 0 < P := by norm_num [P]
  have pp : 0 < p := p0.trans_le hp
  rw [div_mul_div_comm, mul_comm ((2*p)^j), ← div_div]
  apply (div_lt_iff₀ (by positivity : 0<(2*p)^j)).mpr
  exact h.start.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)) j)
    (by norm_num))

end
end TreeAudit.Bands

import TreeAudit.MiddleAsymptotic
import Mathlib.Tactic.NormNum

/-! The three prefix bands of C1 and C8. Bounds in this file are uniform,
not finite samples of the infinite sequence of intervals. -/
namespace TreeAudit.MiddleBands
open Finset
noncomputable section

def P : ℝ := 77 / 100
def Z : ℝ := 113 / 500
def delta : ℝ := 3 / 20
def beta (B : ℕ) : ℝ := 1 + 23/(77*(B:ℝ))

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
    have hp : 0 < (77:ℝ)*B := by linarith
    have hh : (23:ℝ)/(77*B) ≤ 23/(77*2) := by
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


structure Safe (n j B : ℕ) : Prop where
  size : 2450 ≤ n
  top : n ≤ 16500
  fixed : j=42
  width : B=64

theorem choose_band {n : ℕ} (hn : 2450 ≤ n) (he : n ≤ 16500) :
    Safe n 42 64 := ⟨hn,he,rfl,rfl⟩

variable {n j B : ℕ}

theorem Safe.jmin (h : Safe n j B) : 40 ≤ j := by rw [h.fixed];decide

theorem Safe.fits (h : Safe n j B) : 58*j ≤ n := by have := h.size;rw [h.fixed];omega

theorem Safe.slot_sum (h : Safe n j B) :
    ∃ b : ℕ, 5 ≤ b ∧ B = 2^b ∧
      (∑ i : Fin j, 2^min (i.val+1) b) = slots j B ∧ slots j B ≤ n := by
  refine ⟨6,by decide,h.width,?_,?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => 2^min (i+1) 6) j,h.width]
    unfold slots
    apply sum_congr rfl;intro i _
    rcases le_total (i+1) 6 with hi|hi
    · rw [min_eq_left hi,min_eq_left (Nat.pow_le_pow_right (by decide : 0<2) hi)]
    · rw [min_eq_right hi,min_eq_right (Nat.pow_le_pow_right (by decide : 0<2) hi)]
  · rw [h.fixed,h.width]
    exact le_trans (by decide +kernel : slots 42 64 ≤ 2450) h.size

theorem Safe.j_real (h : Safe n j B) : (j:ℝ) ≤ (172:ℝ)/10000*n := by
  have hn : (2450:ℝ) ≤ n := by exact_mod_cast h.size
  rw [h.fixed]; norm_num;linarith

theorem Safe.square_error (h : Safe n j B) :
    (1-P) * j * ((j:ℝ)-1) / (2*(P*n-j)) < 121/1121 := by
  have hn : (2450:ℝ) ≤ n := by exact_mod_cast h.size
  rw [h.fixed];unfold P
  norm_num
  apply (div_lt_iff₀ (by linarith)).mpr;linarith

theorem Safe.cap_real (h : Safe n j B) : (1/P)^j ≤ (2450:ℝ)^2*7/100*delta-delta := by
  rw [h.fixed];norm_num [P,delta]

theorem Safe.mean (h : Safe n j B) : D j B < 1712/1000 := by
  rw [h.fixed,h.width]
  have b := bound_D (B:=64) (by decide) 42
  have hp : (0:ℝ)< 2*P*beta 64-1 := by norm_num [P,beta]
  apply lt_of_mul_lt_mul_left _ hp.le
  exact b.trans_lt (by norm_num [P,beta])

theorem Safe.start (h : Safe n j B) :
    (425:ℝ)/10000*n*(1+D j B/delta)/(1-(676:ℝ)/1000/P) <
    (1:ℝ)/1000 * (2*P)^j := by
  have hn : (n:ℝ) ≤ 16500 := by exact_mod_cast h.top
  have hp : 0 < 1-(676:ℝ)/1000/P := by norm_num [P]
  have hd : 1+D j B/delta ≤ 1+(1712:ℝ)/1000/delta :=
    add_le_add le_rfl (div_le_div_of_nonneg_right h.mean.le (by norm_num [delta]))
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ)≤425/10000*n)) hp.le)
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤425/10000))
    (by norm_num [delta])) hp.le)
  rw [h.fixed];norm_num [delta,P]

end
end TreeAudit.MiddleBands

theorem TreeAudit.MiddleBands.Safe.binary {n j B : ℕ}
    (h : TreeAudit.MiddleBands.Safe n j B) : 2^j ≤ n^4 := by
  rw [h.fixed]
  exact le_trans (by decide +kernel : 2^42 ≤ (2450:ℕ)^4) (Nat.pow_le_pow_left h.size _)

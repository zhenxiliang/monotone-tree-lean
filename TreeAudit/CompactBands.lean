import TreeAudit.CompactAsymptotic
import Mathlib.Tactic.NormNum

/-! The three prefix bands of C1 and C8. Bounds in this file are uniform,
not finite samples of the infinite sequence of intervals. -/
namespace TreeAudit.CompactBands
open Finset
noncomputable section

def P : ℝ := 1533 / 2000
def Z : ℝ := 113 / 500
def delta : ℝ := 1 / 10
def beta (B : ℕ) : ℝ := 1 + 467/(1533*(B:ℝ))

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
    have hp : 0 < (1533:ℝ)*B := by linarith
    have hh : (467:ℝ)/(1533*B) ≤ 467/(1533*2) := by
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
  size : 900 ≤ n
  top : n ≤ 1320
  fixed : j=31
  width : B=32

theorem choose_band {n : ℕ} (hn : 900 ≤ n) (he : n ≤ 1320) :
    Safe n 31 32 := ⟨hn,he,rfl,rfl⟩

variable {n j B : ℕ}

theorem Safe.jmin (h : Safe n j B) : 31 ≤ j := by rw [h.fixed]

theorem Safe.fits (h : Safe n j B) : 29*j ≤ n := by have := h.size;rw [h.fixed];omega

theorem Safe.slot_sum (h : Safe n j B) :
    ∃ b : ℕ, 5 ≤ b ∧ B = 2^b ∧
      (∑ i : Fin j, 2^min (i.val+1) b) = slots j B ∧ slots j B ≤ n := by
  refine ⟨5,by decide,h.width,?_,?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => 2^min (i+1) 5) j,h.width]
    unfold slots
    apply sum_congr rfl;intro i _
    rcases le_total (i+1) 5 with hi|hi
    · rw [min_eq_left hi,min_eq_left (Nat.pow_le_pow_right (by decide : 0<2) hi)]
    · rw [min_eq_right hi,min_eq_right (Nat.pow_le_pow_right (by decide : 0<2) hi)]
  · rw [h.fixed,h.width]
    exact le_trans (by decide +kernel : slots 31 32 ≤ 900) h.size

theorem Safe.j_real (h : Safe n j B) : (j:ℝ) ≤ (345:ℝ)/10000*n := by
  have hn : (900:ℝ) ≤ n := by exact_mod_cast h.size
  rw [h.fixed]; norm_num;linarith

theorem Safe.square_error (h : Safe n j B) :
    (1-P) * j * ((j:ℝ)-1) / (2*(P*n-j)) < 198/1198 := by
  have hn : (900:ℝ) ≤ n := by exact_mod_cast h.size
  rw [h.fixed];unfold P
  norm_num
  apply (div_lt_iff₀ (by linarith)).mpr;linarith

theorem Safe.cap_real (h : Safe n j B) : (1/P)^j ≤ (900:ℝ)^2*5/100*delta-delta := by
  rw [h.fixed];norm_num [P,delta]

theorem Safe.mean (h : Safe n j B) : D j B < 1878/1000 := by
  rw [h.fixed,h.width]
  have b := bound_D (B:=32) (by decide) 31
  have hp : (0:ℝ)< 2*P*beta 32-1 := by norm_num [P,beta]
  apply lt_of_mul_lt_mul_left _ hp.le
  exact b.trans_lt (by norm_num [P,beta])

theorem Safe.start (h : Safe n j B) :
    (473:ℝ)/10000*n*(1+D j B/delta)/(1-(694:ℝ)/1000/P) <
    (24:ℝ)/1000 * (2*P)^j := by
  have hn : (n:ℝ) ≤ 1320 := by exact_mod_cast h.top
  have hp : 0 < 1-(694:ℝ)/1000/P := by norm_num [P]
  have hd : 1+D j B/delta ≤ 1+(1878:ℝ)/1000/delta :=
    add_le_add le_rfl (div_le_div_of_nonneg_right h.mean.le (by norm_num [delta]))
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ)≤473/10000*n)) hp.le)
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤473/10000))
    (by norm_num [delta])) hp.le)
  rw [h.fixed];norm_num [delta,P]

end
end TreeAudit.CompactBands

theorem TreeAudit.CompactBands.Safe.binary {n j B : ℕ}
    (h : TreeAudit.CompactBands.Safe n j B) : 2^j ≤ n^4 := by
  rw [h.fixed]
  exact le_trans (by decide +kernel : 2^31 ≤ (900:ℕ)^4) (Nat.pow_le_pow_left h.size _)

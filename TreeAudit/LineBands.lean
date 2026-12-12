import TreeAudit.LineAsymptotic
import Mathlib.Tactic.NormNum

/-! The three prefix bands of C1 and C8. Bounds in this file are uniform,
not finite samples of the infinite sequence of intervals. -/
namespace TreeAudit.LineBands
open Finset
noncomputable section

def P : ℝ := 768 / 1000
def Z : ℝ := 229 / 1000
def delta : ℝ := 12 / 100
def rho : ℝ := 733 / 1000
def D (_j _B : ℕ) : ℝ := 1750/1000
def width (i : ℕ) := min (i+1) (if i<15 then 5 else 4)
def slots := ∑ i ∈ range 31, 2^(width i)
def smooth (n : ℕ) := 458*n/10000

structure Safe (n j B : ℕ) : Prop where
  size : 650 ≤ n
  top : n ≤ 910
  fixed : j=31
  width32 : B=32

theorem choose_band {n : ℕ} (hn : 650 ≤ n) (he : n ≤ 910) :
    Safe n 31 32 := ⟨hn,he,rfl,rfl⟩

variable {n j B : ℕ}

theorem Safe.jmin (h : Safe n j B) : 31 ≤ j := by rw [h.fixed]

theorem Safe.fits (h : Safe n j B) : 20*j ≤ n := by have := h.size;rw [h.fixed];omega

theorem Safe.slot_sum (h : Safe n j B) :
    ∑ i : Fin j, 2^(width i.val) ≤ n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2^(width i)) j,h.fixed]
  exact le_trans (by decide +kernel : slots ≤ 650) h.size

theorem Safe.j_real (h : Safe n j B) : (j:ℝ) ≤ (477:ℝ)/10000*n := by
  have hn : (650:ℝ) ≤ n := by exact_mod_cast h.size
  rw [h.fixed]; norm_num;linarith

theorem Safe.square_error (h : Safe n j B) :
    (1-P) * j * ((j:ℝ)-1) / (2*(P*n-j)) < 300/1300 := by
  have hn : (650:ℝ) ≤ n := by exact_mod_cast h.size
  rw [h.fixed];unfold P
  norm_num
  apply (div_lt_iff₀ (by linarith)).mpr;linarith

theorem Safe.cap_real (h : Safe n j B) : (1/P)^j ≤ (650:ℝ)^2*8/100*delta-delta := by
  rw [h.fixed];norm_num [P,delta]

theorem Safe.mean (_h : Safe n j B) : D j B ≤ 1750/1000 := le_rfl

theorem Safe.start (h : Safe n j B) :
    (494:ℝ)/10000*n*(1+D j B/delta)/(1-(696:ℝ)/1000/rho) <
    (24:ℝ)/1000 * (2*P)^j := by
  have hn : (n:ℝ) ≤ 910 := by exact_mod_cast h.top
  have hp : 0 < 1-(696:ℝ)/1000/rho := by norm_num [rho]
  have hd : 1+D j B/delta ≤ 1+(1750:ℝ)/1000/delta :=
    add_le_add le_rfl (div_le_div_of_nonneg_right h.mean (by norm_num [delta]))
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ)≤494/10000*n)) hp.le)
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤494/10000))
    (by norm_num [delta])) hp.le)
  rw [h.fixed];norm_num [delta,P,rho]

end
end TreeAudit.LineBands

theorem TreeAudit.LineBands.Safe.binary {n j B : ℕ}
    (h : TreeAudit.LineBands.Safe n j B) : 2^j ≤ n^4 := by
  rw [h.fixed]
  exact le_trans (by decide +kernel : 2^31 ≤ (650:ℕ)^4) (Nat.pow_le_pow_left h.size _)

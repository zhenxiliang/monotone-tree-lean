import TreeAudit.SpectralFixed
open Finset hiding val
open TreeAudit.Prefix TreeAudit.LogFixed TreeAudit.HallFixed TreeAudit.Swap
namespace TreeAudit.SpectralFixed
/-! A1-A2 spectral contribution as an exact ratio of two natural numbers.
    Each division in num is exact; the common denominator is deliberately
    redundant, avoiding any normalization or GCD oracle. -/

def outsideD (n j : ℕ) := product (fun a => bin (n-j) a) (j+1)
def coefficientsD (ell j : ℕ) := product (fun k => bin (ell+k) k) (j+1)
def den (n j ell : ℕ) (q : ℕ → ℕ) :=
  scale j q * outsideD n j * coefficientsD ell j

def num (n h j ell : ℕ) (q : ℕ → ℕ) :=
  total (fun a => counts j q a * (outsideD n j / bin (n-j) a) *
    total (fun k => bin (n-h) k * bin (h-j) (a-k) *
      (coefficientsD ell j / bin (ell+k) k)) (a+1)) (j+1)

variable {n j h ell a k : ℕ}

theorem outside_pos (hj : 2*j ≤ n) : 0 < outsideD n j := by
  rw [outsideD,product_eq]
  apply prod_pos
  intro a ha
  rw [bin_eq]
  exact Nat.choose_pos (by rw [mem_range] at ha;omega)

theorem coefficient_pos (ell j : ℕ) : 0 < coefficientsD ell j := by
  rw [coefficientsD,product_eq]
  apply prod_pos
  intro a _
  rw [bin_eq]
  exact Nat.choose_pos (by omega)

theorem den_pos (hj : 2*j ≤ n) (ell : ℕ) (q : ℕ → ℕ) : 0 < den n j ell q :=
  Nat.mul_pos (Nat.mul_pos (scale_pos j q) (outside_pos hj)) (coefficient_pos ell j)

theorem outside_dvd (n : ℕ) (ha : a ≤ j) : bin (n-j) a ∣ outsideD n j := by
  rw [outsideD,product_eq]
  exact dvd_prod_of_mem (fun i => bin (n-j) i) (mem_range.mpr (Nat.lt_succ_of_le ha))

theorem coeff_dvd (ell : ℕ) (hk : k ≤ j) : bin (ell+k) k ∣ coefficientsD ell j := by
  rw [coefficientsD,product_eq]
  exact dvd_prod_of_mem (fun i => bin (ell+i) i) (mem_range.mpr (Nat.lt_succ_of_le hk))

theorem inner_exact (n h ell : ℕ) (ha : a ≤ j) :
    ((total (fun k => bin (n-h) k * bin (h-j) (a-k) *
      (coefficientsD ell j / bin (ell+k) k)) (a+1)):ℝ) =
    (∑ k ∈ range (a+1), ((n-h).choose k:ℝ)*(h-j).choose (a-k)*coeff ell k) *
      (coefficientsD ell j:ℝ) := by
  rw [total_real,sum_mul]
  apply sum_congr rfl
  intro k hk
  have hh : k ≤ j := (Nat.le_of_lt_succ (mem_range.mp hk)).trans ha
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_div_charZero (coeff_dvd ell hh),bin_eq,bin_eq,bin_eq]
  unfold coeff
  ring

theorem spectral_ratio (hj : 2*j ≤ n) (h ell : ℕ) (q : ℕ → ℕ) :
    spectral n h ell (widths j q) = (num n h j ell q:ℝ)/den n j ell q := by
  have hs : 0 < (scale j q:ℝ) := Nat.cast_pos.mpr (scale_pos _ _)
  have hu : 0 < (outsideD n j:ℝ) := Nat.cast_pos.mpr (outside_pos hj)
  have hv : 0 < (coefficientsD ell j:ℝ) := Nat.cast_pos.mpr (coefficient_pos _ _)
  rw [spectral_eq,num,total_real,sum_div]
  apply sum_congr rfl
  intro a ha
  have h1 := Nat.le_of_lt_succ (mem_range.mp ha)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_div_charZero (outside_dvd n h1),
    bin_eq,inner_exact n h ell h1,den,Nat.cast_mul,Nat.cast_mul]
  unfold score
  have hq : 0 < ((n-j).choose a:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  field_simp
  ring

end TreeAudit.SpectralFixed

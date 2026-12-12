import TreeAudit.Budget
import TreeAudit.Cutoffs

/-! Coarse terminal Hall target from the tail capacity alone.
Unlike the refined terminal fee this needs no search over witness sizes. -/
namespace TreeAudit.FlatHall
open Finset Candidate
noncomputable section

variable {g n x k d : ℕ}

theorem ratio_step (hk : k ≤ g) (hg : g ≤ x) :
    ((x+1).choose k:ℝ) / ((x+1).choose g:ℝ) ≤ (x.choose k:ℝ) / (x.choose g:ℝ) := by
  have p := Nat.choose_pos hg
  have r := Nat.choose_pos (hg.trans (Nat.le_succ x))
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  norm_cast
  apply le_of_mul_le_mul_left _ (show 0 < x+1 by omega)
  have a := Nat.choose_mul_succ_eq x k
  have b := Nat.choose_mul_succ_eq x g
  calc
    _ = (x+1).choose k * (x+1).choose g * (x+1-g) := by rw [mul_assoc ((x+1).choose k),← b];ring
    _ ≤ (x+1).choose k * (x+1).choose g * (x+1-k) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [mul_right_comm,← a];ring

theorem ratio_comp (hk : k ≤ g) (hg : g ≤ x) (hx : x ≤ n) :
    (n.choose k:ℝ) / (n.choose g:ℝ) ≤ (x.choose k:ℝ) / (x.choose g:ℝ) := by
  induction n,hx using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih => exact (ratio_step hk (hg.trans h)).trans ih

theorem leaf_ratio (hd : 1 ≤ d) (hn : d ≤ n) (hg : n-(d-1) ≤ x) (hx : x ≤ n) :
    (G n d:ℝ) / (n.choose d:ℝ) ≤ ratio true x (n-(d-1)) := by
  have e : n-(d-1)-1=n-d := by omega
  have eq : n-(d-1)=n-d+1 := by omega
  unfold ratio numerator denominator
  rw [if_pos rfl,e,eq,Cutoffs.tail_spec hn,Cutoffs.partialSum_spec,← Nat.choose_symm hn]
  rw [Nat.cast_sum,Nat.cast_sum]
  simp only [div_eq_mul_inv,sum_mul]
  refine sum_le_sum (fun k hk => ?_)
  simp only [← div_eq_mul_inv]
  exact ratio_comp (by have := mem_range.mp hk;omega) (by omega) hx

theorem eligible_cutoff {t : ℕ} (hg : 2 ≤ n-t) (hx : Eligible n t true x) :
    1 ≤ cutoff true x (n-t) := by
  let g := n-t
  have gx : g ≤ x := hx.1
  have hg' : 2 ≤ g := hg
  have dn : 0 < denominator x g := Nat.choose_pos (by omega)
  have cap : 1 ≤ ratio true x g := by
    apply (one_le_div (by exact_mod_cast dn : (0:ℝ)<denominator x g)).mpr
    apply Nat.cast_le.mpr
    unfold numerator
    rw [if_pos rfl]
    exact single_le_sum (f:=fun i => x.choose i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have gt : g < x := by
    by_contra! h
    have small := hx.2.2.1
    change (g:ℝ) * ratio true x g < 2 * ((x-g+1:ℕ):ℝ) at small
    rw [Nat.sub_eq_zero_of_le h] at small
    have e : (2:ℝ) ≤ g := by exact_mod_cast hg'
    norm_num at small
    nlinarith
  have two : 2 ≤ (x-1).choose (g-1) := by
    have h := Nat.choose_le_choose (g-1) (show g ≤ x-1 by omega)
    rw [Nat.choose_symm (by omega : 1 ≤ g), Nat.choose_one_right] at h
    exact hg'.trans h
  have r := mul_le_mul cap (show (2:ℝ) ≤ (x-1).choose (g-1) by exact_mod_cast two)
    (by norm_num) (zero_le_one.trans cap)
  unfold cutoff
  change 1 ≤ ratio true x g * _ / 2
  linarith

def limit (n t : ℕ) (K : ℝ) := K * ((n-t:ℕ):ℝ)^2 / 2 - ((n-t:ℕ):ℝ)
def price (n t : ℕ) (K u : ℝ) := (1+u) ^ limit n t K

theorem terminal_fee {t : ℕ} {K u : ℝ} (hg : 2 ≤ n-t)
    (hu : 0 ≤ u) (hk : K ≤ (G n (t+1):ℝ) / (n.choose (t+1):ℝ))
    (hx : Eligible n t true x) :
    ((0:ℕ):ℝ)+1 ≤ cutoff true x (n-t) ∧
    price n t K u ≤ value (n-t) 0 u true x := by
  have cut := eligible_cutoff hg hx
  have bound : K ≤ ratio true x (n-t) := by
    apply hk.trans
    simpa using leaf_ratio (show 1 ≤ t+1 by omega) (by omega : t+1≤n)
      (by simpa using hx.1 : n-(t+1-1) ≤ x) hx.2.1
  constructor
  · simpa using cut
  unfold value price limit
  simp only [Nat.cast_zero,zero_div,sub_zero,mul_one]
  have hbase : 1 ≤ 1+u := by linarith
  apply le_trans _ (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hbase) _) cut)
  apply Real.rpow_le_rpow_of_exponent_le hbase
  have h := mul_le_mul_of_nonneg_left bound (sq_nonneg ((n-t:ℕ):ℝ))
  linarith

end
end TreeAudit.FlatHall

import RateBase
/-! Elementary two-sided estimates at the maximum term of the binomial expansion. -/
namespace MO168099
noncomputable section
open Finset
variable {d n k : ℕ} {x : ℝ}

def piece (n : ℕ) (x : ℝ) (k : ℕ) := x^k * (n.choose k : ℝ)

theorem sum_pieces (n : ℕ) (x : ℝ) : (1+x)^n = ∑ k ∈ range (n+1), piece n x k := by
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one,piece]

theorem lower_expansion (hx : 1 ≤ x) (h : 2^d ≤ TreeAudit.G n d) :
    (2*x)^d ≤ (1+x)^n := by
  have hp := zero_le_one.trans hx
  have g : (2:ℝ)^d ≤ (TreeAudit.G n d : ℝ) := by exact_mod_cast h
  rw [sum_pieces,mul_pow,mul_comm]
  apply (mul_le_mul_of_nonneg_left g (by positivity)).trans
  rw [TreeAudit.G,Nat.cast_sum,mul_sum]
  calc
    _ ≤ ∑ k ∈ Icc d n, piece n x k :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hx (mem_Icc.mp hk).1) (Nat.cast_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun k hk => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hk).2))
      (fun i _ _ => by unfold piece;positivity)

theorem step (n k : ℕ) (x : ℝ) :
    piece n x (k+1) * ((k:ℝ)+1) = piece n x k * (x * ((n-k:ℕ):ℝ)) := by
  have e : (n.choose (k+1):ℝ) * ((k:ℝ)+1) = (n.choose k:ℝ) * ((n-k:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  rw [piece,piece,pow_succ,mul_assoc (x^k*x),e]
  ring

theorem peak (hd : d < n) (hx : x = (d:ℝ)/(n-d:ℕ)) (hk : k ≤ n) :
    piece n x k ≤ piece n x d := by
  have pn : (0:ℝ) < (n-d:ℕ) := Nat.cast_pos.mpr (by omega)
  have px : 0 ≤ x := by rw [hx];positivity
  have center : x*(n-d:ℕ) = d := by rw [hx,div_mul_cancel₀ _ pn.ne']
  rcases le_total k d with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k lt ih =>
      apply le_trans _ (ih (by omega))
      have aux : (k:ℝ)+1 ≤ x*((n-k:ℕ):ℝ) := by
        have a : (k:ℝ)+1 ≤ d := by exact_mod_cast lt
        rw [←center] at a
        exact a.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) px)
      apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+1 by positivity)
      rw [step]
      exact mul_le_mul_of_nonneg_left aux (by unfold piece;positivity)
  · induction k,h using Nat.le_induction with
    | base => exact le_rfl
    | succ k ge ih =>
      apply le_trans _ (ih (by omega))
      have aux : x*((n-k:ℕ):ℝ) ≤ (k:ℝ)+1 := by
        refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show n-k ≤ n-d by omega)) px).trans ?_
        rw [center]
        exact (Nat.cast_le.mpr ge).trans (le_add_of_nonneg_right zero_le_one)
      apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+1 by positivity)
      rw [step]
      exact mul_le_mul_of_nonneg_left aux (by unfold piece;positivity)

theorem upper_expansion (hd : d < n) (hx : x = (d:ℝ)/(n-d:ℕ))
    (h : TreeAudit.G n d < 2^d) : (1+x)^n ≤ ((n:ℝ)+1)*(2*x)^d := by
  have px : 0 ≤ x := by rw [hx];positivity
  have hi : n.choose d ≤ TreeAudit.G n d :=
    single_le_sum (f:=fun k => n.choose k) (fun _ _ => Nat.zero_le _)
      (mem_Icc.mpr ⟨le_refl d,hd.le⟩)
  have cmp : (n.choose d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast hi.trans h.le
  have term : piece n x d ≤ (2*x)^d := by
    rw [piece,mul_pow,mul_comm ((2:ℝ)^d)]
    exact mul_le_mul_of_nonneg_left cmp (by positivity)
  have bound (k : ℕ) (hk : k ∈ range (n+1)) : piece n x k ≤ (2*x)^d :=
    (peak hd hx (Nat.le_of_lt_succ (mem_range.mp hk))).trans term
  rw [sum_pieces]
  simpa only [card_range,nsmul_eq_mul,Nat.cast_add_one] using
    sum_le_card_nsmul _ _ _ bound
end
end MO168099

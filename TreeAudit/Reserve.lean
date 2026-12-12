import TreeAudit.Candidate
import TreeAudit.Cutoffs

/-! Integer checks of L_x >= e+1 for the actual matching targets.
The stronger test here does not need the second filter L_x < 2^t. -/
namespace TreeAudit.Reserve
open Candidate Cutoffs

def fastC (x k : ℕ) := x.descFactorial k / k.factorial

def one (t n e : ℕ) (leaf : Bool) (x : ℕ) : Bool :=
  let g := n-t
  let D := fastC x (g-1)
  let C := fastC (x-1) (g-1)
  let B := if leaf then partialSum x g else D
  decide (x < g) || decide (2*(e+1) ≤ C) ||
    decide (2*(x-g+1)*D ≤ g*B) || decide (2*(e+1)*D ≤ C*B)

def valid (t n e : ℕ) (leaf : Bool) :=
  (List.range (n+1)).all (one t n e leaf)

theorem fast_eq (x k : ℕ) : fastC x k = x.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial x k).symm

theorem enough {n t e : ℕ} {leaf : Bool}
    (hg : 2 ≤ n-t) (h : valid t n e leaf = true) (x : ℕ)
    (hx : Eligible n t leaf x) :
    (e:ℝ)+1 ≤ cutoff leaf x (n-t) := by
  obtain ⟨gx,xn,hk,_⟩ := hx
  have hc := List.all_eq_true.mp h x (List.mem_range.mpr (Nat.lt_succ_of_le xn))
  let g := n-t
  let D := denominator x g
  let B := numerator leaf x g
  let C := (x-1).choose (g-1)
  have hd : 0 < D := Nat.choose_pos (by omega)
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have ble : D ≤ B := by
    unfold B numerator
    split
    · exact Finset.single_le_sum (f:=fun j => x.choose j) (fun j _ => Nat.zero_le _)
        (Finset.mem_range.mpr (show g-1 < g by omega))
    · exact le_rfl
  have cond : (2*(e+1) ≤ C ∨ 2*(x-g+1)*D ≤ g*B) ∨ 2*(e+1)*D ≤ C*B := by
    simpa only [one,fast_eq,partialSum_spec,Bool.or_eq_true,decide_eq_true_eq,
      not_lt.mpr gx,false_or,C,B,D,g,numerator,denominator] using hc
  have out : 2*(e+1)*D ≤ C*B := by
    rcases cond with (hmin | hmax) | final
    · exact Nat.mul_le_mul hmin ble
    · have hreal : (g:ℝ) * B < 2*((x-g+1:ℕ):ℝ)*D := by
        change (g:ℝ) * ((B:ℝ) / D) < _ at hk
        rw [← mul_div_assoc, div_lt_iff₀ hd'] at hk
        exact hk
      exact False.elim ((not_le_of_gt hreal) (by exact_mod_cast hmax))
    · exact final
  change _ ≤ ((B:ℝ)/D)*C/2
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),div_mul_eq_mul_div,le_div_iff₀ hd',
    mul_comm ((e:ℝ)+1),mul_comm (B:ℝ)]
  exact_mod_cast out
end TreeAudit.Reserve

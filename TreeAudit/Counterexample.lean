import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
V7, depth 70. The old special bound 2*gamma controls the total mass but can
fail as a bound for N times each individual mass. This does not contradict
the inequality for the whole row, or a proof omitting the special bound.

The 12 inputs are four blocks of three bits. In rows 3,6,9 each new block
acts bijectively for any values of earlier blocks. The lemmas below allow
arbitrary such triangular permutations. The fourth block is unused in those
rows. Besides one fixed slot in each of the three rows, all other row groups
are full. The second histogram opens one additional slot in the first row.
-/

namespace TreeAudit.Counterexample

open Finset

abbrev V := Fin 8

/-- Weighted sum over all four input blocks, with a triangular projection
onto the three distinguished groups. -/
def projected (a : Equiv.Perm V) (b : V → Equiv.Perm V)
    (c : V → V → Equiv.Perm V) (f : V → V → V → ℚ) : ℚ :=
  ∑ x : V, ∑ y : V, ∑ z : V, ∑ _ : V, f (a x) (b x y) (c x y z)

/-- Any triangular block permutations give precisely the uniform
eightfold weighted sum. -/
theorem uniform (a : Equiv.Perm V) (b : V → Equiv.Perm V)
    (c : V → V → Equiv.Perm V) (f : V → V → V → ℚ) :
    projected a b c f = 8 * ∑ x : V, ∑ y : V, ∑ z : V, f x y z := by
  unfold projected
  simp only [V, Fin.sum_const, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]
  congr 1
  calc
    _ = ∑ x : V, ∑ y : V, ∑ z : V, f (a x) (b x y) z := by
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
        Equiv.sum_comp (c x y) (f (a x) (b x y))
    _ = ∑ x : V, ∑ y : V, ∑ z : V, f (a x) y z := by
      exact sum_congr rfl fun x _ =>
        Equiv.sum_comp (b x) (fun y => ∑ z : V, f (a x) y z)
    _ = _ := Equiv.sum_comp a (fun x => ∑ y : V, ∑ z : V, f x y z)

def miss (x : V) : ℕ := if x.val = 0 then 0 else 1
def missTwo (x : V) : ℕ := if x.val < 2 then 0 else 1

private theorem block (f : ℕ → ℚ) :
    (∑ x : V, f (miss x)) = f 0 + 7*f 1 := by
  rw [Fin.sum_univ_eight]
  change f 0 + f 1 + f 1 + f 1 + f 1 + f 1 + f 1 + f 1 = _
  ring
private theorem blockTwo (f : ℕ → ℚ) :
    (∑ x : V, f (missTwo x)) = 2*f 0 + 6*f 1 := by
  rw [Fin.sum_univ_eight]
  change f 0 + f 0 + f 1 + f 1 + f 1 + f 1 + f 1 + f 1 = _
  ring

private theorem doubleBlock (f : ℕ → ℚ) (k : ℕ) :
    (∑ y : V, ∑ z : V, f (k + miss y + miss z)) =
      f k + 14 * f (k+1) + 49 * f (k+2) := by
  rw [block (fun r => ∑ z : V, f (k + r + miss z))]
  rw [block (fun r => f (k + 0 + r)), block (fun r => f (k + 1 + r))]
  simp only [Nat.add_zero, Nat.add_assoc]
  norm_num
  ring

/-- Histogram 8(1+7z)^3, in the stronger form of an identity for every
rational test function of the number of missing coordinates. -/
theorem histogram0 (a : Equiv.Perm V) (b : V → Equiv.Perm V)
    (c : V → V → Equiv.Perm V) (f : ℕ → ℚ) :
    projected a b c (fun x y z => f (miss x + miss y + miss z)) =
      8*f 0 + 168*f 1 + 1176*f 2 + 2744*f 3 := by
  rw [uniform]
  rw [block (fun r => ∑ y : V, ∑ z : V, f (r + miss y + miss z))]
  rw [doubleBlock, doubleBlock]
  norm_num
  ring

/-- Histogram 8(2+6z)(1+7z)^2. -/
theorem histogram1 (a : Equiv.Perm V) (b : V → Equiv.Perm V)
    (c : V → V → Equiv.Perm V) (f : ℕ → ℚ) :
    projected a b c (fun x y z => f (missTwo x + miss y + miss z)) =
      16*f 0 + 272*f 1 + 1456*f 2 + 2352*f 3 := by
  rw [uniform]
  rw [blockTwo (fun r => ∑ y : V, ∑ z : V, f (r + miss y + miss z))]
  rw [doubleBlock, doubleBlock]
  norm_num
  ring

def coeff (k : ℕ) : ℚ := 1 / ((9+k).choose k : ℚ)
def M : ℚ := (2 * 69 / 93 : ℚ)^12
def delta : ℚ := 587/1000
def w0 : ℚ := 1 / (delta + (8*coeff 0 + 168*coeff 1 + 1176*coeff 2 + 2744*coeff 3) / M)
def w1 : ℚ := 1 / (delta + (16*coeff 0 + 272*coeff 1 + 1456*coeff 2 + 2352*coeff 3) / M)

private theorem coeff_zero : coeff 0 = 1 := by norm_num [coeff]
private theorem coeff_one : coeff 1 = 1/10 := by rfl
private theorem coeff_two : coeff 2 = 1/55 := by rfl
private theorem coeff_three : coeff 3 = 1/220 := by rfl

/-- Four unused available coordinates and twenty-one missing slots in
the three distinguished groups give the denominator 4*w0+21*w1. -/
theorem pointwise_failure :
    0 < w0 ∧ 0 < w1 ∧ 24*w0 > 4*w0 + 21*w1 := by
  norm_num [w0,w1,coeff_zero,coeff_one,coeff_two,coeff_three,delta,M]


def total : ℚ := 4*w0 + 21*w1
def gamma : ℚ :=
  let r : ℚ := 19857/10000
  let lam : ℚ := (9*24)/33
  (25 - lam) / (25 - lam - r)
def moment : ℚ := 907438/10000000

theorem hypotheses : 0 < total ∧ 0 < gamma ∧ 0 < moment := by
  obtain ⟨h0,h1,_⟩ := pointwise_failure
  refine ⟨?_,?_,?_⟩
  · unfold total
    positivity
  · norm_num [gamma]
  · norm_num [moment]

theorem scaled_failure :
    24 * (2 * gamma * w0 / total) > 2 * gamma := by
  obtain ⟨ht,hg,_⟩ := hypotheses
  have h : total < 24*w0 := pointwise_failure.2.2
  rw [← mul_div_assoc, gt_iff_lt, lt_div_iff₀ ht]
  linarith only [mul_lt_mul_of_pos_left h (show 0 < 2*gamma by positivity)]

theorem aggregate_mass :
    3 * (2*gamma*w0/total) + 21 * (2*gamma*w1/total) < 2*gamma := by
  obtain ⟨ht,hg,_⟩ := hypotheses
  have h0 := pointwise_failure.1
  have h : 3*w0+21*w1 < total := by unfold total; linarith
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_lt_iff₀ ht]
  linarith only [mul_lt_mul_of_pos_left h (show 0 < 2*gamma by positivity)]

set_option maxHeartbeats 1000000 in
/-- The old aggregate estimate still works on this same numerical instance.
One unused extension leads to the center and is therefore excluded. -/
theorem aggregate_product :
    (1 + 2 * gamma * moment * w0 / total)^3 *
      (1 + 2 * gamma * moment * w1 / total)^21 ≤
      1 + (3*w0+21*w1) / total * ((1 + 2*gamma*moment/25)^25 - 1) := by
  norm_num [total, gamma, moment, w0, w1, delta, M,
    coeff_zero,coeff_one,coeff_two,coeff_three]

/-- A missing-coordinate count when the additional slot is any nonzero value. -/
def extraSlot (v x : V) : ℕ := if x = 0 ∨ x = v then 0 else 1

private theorem extra_relabel {v : V} (hv : v ≠ 0) (x : V) :
    extraSlot v x = missTwo (Equiv.swap v 1 x) := by
  by_cases h : x = v
  · subst x
    rw [Equiv.swap_apply_left]
    simp only [extraSlot, or_true, if_true]
    rfl
  by_cases h1 : x = 1
  · subst x
    rw [Equiv.swap_apply_right]
    simp only [extraSlot, h, or_false, if_neg (show (1 : V) ≠ 0 by decide)]
    unfold missTwo
    have hv0 : v.val ≠ 0 := fun t => hv (Fin.ext t)
    have hv1 : v.val ≠ 1 := fun t => h (Fin.ext t.symm)
    have hp : ¬v.val < 2 := by omega
    rw [if_neg hp]
  rw [Equiv.swap_apply_of_ne_of_ne h h1]
  by_cases h0 : x = 0
  · subst x
    simp only [extraSlot, true_or, if_true]
    rfl
  have hx0 : x.val ≠ 0 := fun t => h0 (Fin.ext t)
  have hx1 : x.val ≠ 1 := fun t => h1 (Fin.ext t)
  have hp : ¬x.val < 2 := by omega
  simp only [extraSlot, h0, h, or_self, if_false, missTwo, hp]

/-- A score after opening one new slot in any of the three groups. -/
def opened (r : Fin 3) (v x y z : V) : ℕ :=
  match r.val with
  | 0 => extraSlot v x + miss y + miss z
  | 1 => miss x + extraSlot v y + miss z
  | _ => miss x + miss y + extraSlot v z

theorem histogram_opened (a : Equiv.Perm V) (b : V → Equiv.Perm V)
    (c : V → V → Equiv.Perm V) (f : ℕ → ℚ) (r : Fin 3) (v : V) (hv : v ≠ 0) :
    projected a b c (fun x y z => f (opened r v x y z)) =
      16*f 0 + 272*f 1 + 1456*f 2 + 2352*f 3 := by
  rw [← histogram1 a b c f, uniform, uniform]
  congr 1
  let e := Equiv.swap v (1 : V)
  unfold opened
  split
  · simp only [extra_relabel hv]
    exact Equiv.sum_comp e (fun x => ∑ y : V, ∑ z : V, f (missTwo x + miss y + miss z))
  · rw [sum_comm]
    simp only [extra_relabel hv, Nat.add_comm (miss _) (missTwo _)]
    exact Equiv.sum_comp e (fun x => ∑ y : V, ∑ z : V, f (missTwo x + miss y + miss z))
  · calc
      _ = ∑ x : V, ∑ z : V, ∑ y : V, f (miss x + miss y + extraSlot v z) :=
        sum_congr rfl (fun x _ => sum_comm)
      _ = _ := by
        rw [sum_comm]
        simp only [extra_relabel hv, Nat.add_comm (_ + _) (missTwo _), ← Nat.add_assoc]
        exact Equiv.sum_comp e (fun x => ∑ y : V, ∑ z : V, f (missTwo x + miss y + miss z))

/-- From a triangular projection and the literal binomial-kernel weights,
the same strict counterexample holds independently of group and slot. -/
theorem triangular_failure (a : Equiv.Perm V) (b : V → Equiv.Perm V)
    (c : V → V → Equiv.Perm V) (r : Fin 3) (v : V) (hv : v ≠ 0) :
    let x := 1 / (delta + projected a b c
      (fun i j k => coeff (miss i + miss j + miss k)) / M)
    let y := 1 / (delta + projected a b c
      (fun i j k => coeff (opened r v i j k)) / M)
    0 < x ∧ 0 < y ∧ 24 * x > 4 * x + 21 * y := by
  dsimp only
  rw [histogram0 a b c coeff, histogram_opened a b c coeff r v hv]
  exact pointwise_failure

end TreeAudit.Counterexample

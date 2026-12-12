import TreeAudit.Incidence
import TreeAudit.Tree
import Mathlib.Tactic.FieldSimp

/-! A7 in integer form. Choose the least ground size x supporting the
number of direct successors. The colex shadow bounds are supplied separately. -/

namespace TreeAudit.Candidate
open Finset
noncomputable section
open scoped Classical

def denominator (x g : ℕ) := x.choose (g-1)
def numerator (leaf : Bool) (x g : ℕ) : ℕ :=
  if leaf then ∑ k ∈ range g, x.choose k else denominator x g
def ratio (leaf : Bool) (x g : ℕ) : ℝ :=
  (numerator leaf x g : ℝ) / (denominator x g : ℝ)
def cutoff (leaf : Bool) (x g : ℕ) : ℝ :=
  ratio leaf x g * ((x-1).choose (g-1) : ℝ) / 2

/-- Exactly the two strict filters used by the Hall enumeration. -/
def Eligible (n t : ℕ) (leaf : Bool) (x : ℕ) : Prop :=
  n-t ≤ x ∧ x ≤ n ∧
  (n-t : ℕ) * ratio leaf x (n-t) < (2:ℝ) * ((x-(n-t)+1 : ℕ) : ℝ) ∧
  cutoff leaf x (n-t) < (2:ℝ)^t

def value (g e : ℕ) (a : ℝ) (leaf : Bool) (x : ℕ) : ℝ :=
  let L := cutoff leaf x g
  let κ := ratio leaf x g
  (L-(e : ℝ)) * (1+a)^((g:ℝ)^2*κ/2*(1-(e:ℝ)/L)-(g:ℝ))

def values (n t e : ℕ) (a : ℝ) (leaf : Bool) : Finset ℝ :=
  ((range (n+1)).filter (Eligible n t leaf)).image (value (n-t) e a leaf)

/-- Integer binomial bracketing. In the boundary case x=g, the left
inequality uses the positivity of the shadow itself. -/
theorem bracket {n g s : ℕ} (hg : 2 ≤ g) (hgn : g ≤ n)
    (hpos : 0 < s) (hbound : s ≤ n.choose (g-1)) :
    ∃ x, g ≤ x ∧ x ≤ n ∧ (x-1).choose (g-1) ≤ s ∧ s ≤ x.choose (g-1) := by
  have hex : ∃ x : ℕ, g ≤ x ∧ s ≤ x.choose (g-1) := ⟨n,hgn,hbound⟩
  let x := Nat.find hex
  have hx : g ≤ x ∧ s ≤ x.choose (g-1) := Nat.find_spec hex
  refine ⟨x,hx.1,Nat.find_min' hex ⟨hgn,hbound⟩,?_,hx.2⟩
  by_cases he : x = g
  · rw [he,Nat.choose_self]
    exact hpos
  · have hm : ¬ (g ≤ x-1 ∧ s ≤ (x-1).choose (g-1)) :=
      Nat.find_min hex (show x-1 < x by omega)
    exact le_of_not_ge (fun h => hm ⟨by omega,h⟩)

theorem ratio_nonneg (b : Bool) (x g : ℕ) : 0 ≤ ratio b x g := by
  unfold ratio
  positivity

/-- Integral shadow incidence estimates and a Hall obstruction imply
a real candidate and both lower bounds needed in the density lemma. -/
theorem from_counts {n t x s u r : ℕ} (leaf : Bool)
    (hg : 2 ≤ n-t) (hx : n-t ≤ x) (hn : x ≤ n) (hs : 0 < s)
    (hlow : (x-1).choose (n-t-1) ≤ s) (hsize : u ≤ 2^t)
    (hdef : r < 2*u)
    (hi : (n-t)*u ≤ (x-(n-t)+1)*s)
    (hshadow : s*numerator leaf x (n-t) ≤ r*denominator x (n-t)) :
    Eligible n t leaf x ∧ cutoff leaf x (n-t) < (u:ℝ) ∧
      ratio leaf x (n-t)*(s:ℝ)/2 < (u:ℝ) := by
  let g := n-t
  let K := ratio leaf x g
  have hD : 0 < (denominator x g : ℝ) := by
    exact_mod_cast (Nat.choose_pos (n:=x) (k:=g-1) (by omega))
  have lower : K*(s:ℝ) ≤ (r:ℝ) := by
    change ((numerator leaf x g : ℝ) / (denominator x g : ℝ)) * s ≤ r
    rw [div_mul_eq_mul_div, div_le_iff₀ hD, mul_comm (numerator leaf x g : ℝ)]
    exact_mod_cast hshadow
  have small : K*(s:ℝ) < 2*(u:ℝ) := lt_of_le_of_lt lower (by exact_mod_cast hdef)
  have hg' : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have step : (g:ℝ) * K < 2 * ((x-g+1 : ℕ):ℝ) := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ s by positivity)
    have c1 := mul_lt_mul_of_pos_left small hg'
    have c2 : (g:ℝ)*u ≤ ((x-g+1 : ℕ):ℝ)*s := by exact_mod_cast hi
    nlinarith only [c1,c2]
  have llt : cutoff leaf x g < (u:ℝ) := by
    have a : ((x-1).choose (g-1):ℝ) ≤ s := by exact_mod_cast hlow
    have m := mul_le_mul_of_nonneg_left a (show 0 ≤ K from ratio_nonneg _ _ _)
    change K * _ / 2 < _
    linarith only [small,m]
  exact ⟨⟨hx,hn,step,llt.trans_le (by exact_mod_cast hsize)⟩,llt,
    (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa only [mul_comm (u:ℝ)] using small)⟩

end
end TreeAudit.Candidate

import TreeAudit.Tree
import Mathlib.Logic.Equiv.Fin.Basic

/-!
D1. Ordinary concatenation on disjoint coordinate blocks.
Throughout the first tree, the second label is the second tree's root.
This works without assuming either root label is empty.
-/

namespace TreeAudit.Join

open Finset

variable {a b n m i j : ℕ}

/-- The ordered pair of subset labels, on disjoint coordinates. -/
def blocks (A : Cube n) (B : Cube m) : Cube (n+m) :=
  (A.disjSum B).map finSumFinEquiv.toEmbedding

theorem blocks_eq {A A' : Cube n} {B B' : Cube m} :
    blocks A B = blocks A' B' ↔ A = A' ∧ B = B' := by
  unfold blocks
  rw [(map_injective _).eq_iff, disjSum_inj]

theorem left_strict {A A' : Cube n} (B : Cube m) (h : A ⊂ A') :
    blocks A B ⊂ blocks A' B := by
  apply map_ssubset_map.mpr
  refine Finset.ssubset_iff_subset_ne.mpr ⟨disjSum_mono h.1 (Subset.refl _), ?_⟩
  exact fun e => (Finset.ssubset_iff_subset_ne.mp h).2 (disjSum_inj.mp e).1

theorem right_strict (A : Cube n) {B B' : Cube m} (h : B ⊂ B') :
    blocks A B ⊂ blocks A B' := by
  apply map_ssubset_map.mpr
  refine Finset.ssubset_iff_subset_ne.mpr ⟨disjSum_mono (Subset.refl _) h.1, ?_⟩
  exact fun e => (Finset.ssubset_iff_subset_ne.mp h).2 (disjSum_inj.mp e).2

/-- A prefix of length at most a. -/
def headWord (a : ℕ) (x : Word i) : Word (min i a) :=
  fun k => x ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left _ _)⟩

/-- All bits after the first a. -/
def tailWord (a : ℕ) (x : Word i) : Word (i-a) :=
  fun k => x ⟨a+k.val, by omega⟩

def joined (a : ℕ) (f : Labels n) (g : Labels m) : Labels (n+m) :=
  fun i x => blocks (f (min i a) (headWord a x)) (g (i-a) (tailWord a x))

def first (a k : ℕ) (x : Word (a+k)) : Word a := fun r => x (r.castAdd k)
def last (a k : ℕ) (x : Word (a+k)) : Word k := fun r => x (r.natAdd a)

private theorem label_eq (f : Labels n) (x : Word i) (y : Word j) (e : i=j)
    (h : ∀ k l, k.val = l.val → x k = y l) : f i x = f j y := by
  subst j
  exact congrArg (f i) (funext fun k => h k k rfl)

theorem early (f : Labels n) (g : Labels m) (h : i ≤ a) (x : Word i) :
    joined a f g i x = blocks (f i x) (g 0 (fun _ => false)) := by
  unfold joined
  apply congrArg₂ blocks
  · apply label_eq _ _ _ (min_eq_left h)
    intro k l eq
    exact congrArg x (Fin.ext eq)
  · apply label_eq _ _ _ (Nat.sub_eq_zero_of_le h)
    intro k l _
    exact Fin.elim0 l

theorem late (f : Labels n) (g : Labels m) (a k : ℕ) (x : Word (a+k)) :
    joined a f g (a+k) x = blocks (f a (first a k x)) (g k (last a k x)) := by
  unfold joined
  apply congrArg₂ blocks
  · apply label_eq _ _ _ (min_eq_right (Nat.le_add_right a k))
    intro i j eq
    exact congrArg x (Fin.ext eq)
  · apply label_eq _ _ _ (Nat.add_sub_cancel_left a k)
    intro i j eq
    exact congrArg x (Fin.ext (congrArg (a+·) eq))

theorem isLabelling {f : Labels n} {g : Labels m}
    (hf : IsLabelling a f) (hg : IsLabelling b g) :
    IsLabelling (a+b) (joined a f g) := by
  constructor
  · intro i hi x
    by_cases h : i < a
    · rw [early f g h.le, early f g h]
      exact left_strict _ (hf.step i h x)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      change joined a f g (a+k) (parent x) ⊂ joined a f g (a+(k+1)) x
      rw [late f g a k, late f g a (k+1)]
      exact right_strict _ (hg.step k (by omega) (last a (k+1) x))
  · intro i hi x y eq
    by_cases h : i ≤ a
    · rw [early f g h, early f g h, blocks_eq] at eq
      exact hf.inj _ h eq.1
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
      rw [late f g a k, late f g a k, blocks_eq] at eq
      have one := hf.inj _ le_rfl eq.1
      have two := hg.inj _ (show k ≤ b by omega) eq.2
      funext z
      exact Fin.addCases (motive := fun z => x z = y z)
        (fun t => congrFun one t) (fun t => congrFun two t) z
  · intro i j hij hj x y eq
    unfold joined at eq
    obtain ⟨one,two⟩ := blocks_eq.mp eq
    by_cases h : i < a
    · exact hf.sep _ _ (by omega) (min_le_right j a) _ _ one
    · exact hg.sep _ _ (by omega) (show j-a ≤ b by omega) _ _ two

/-- D1 for the actual tree-embedding predicate, including zero depths. -/
theorem embeds_add (ha : Embeds a n) (hb : Embeds b m) :
    Embeds (a+b) (n+m) := by
  obtain ⟨f,hf⟩ := ha
  obtain ⟨g,hg⟩ := hb
  exact ⟨joined a f g, isLabelling hf hg⟩

/-- Subadditivity of the minimum required dimension. -/
theorem dimension_add_le (a b : ℕ) :
    dimension (a+b) ≤ dimension a + dimension b :=
  dimension_le (embeds_add (dimension_spec a) (dimension_spec b))

end TreeAudit.Join

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A complete binary tree has all binary strings of lengths 0 through d.
The parent map drops the last bit. Labels may gain several coordinates.
No condition is imposed on inclusion between incomparable vertices.
-/
namespace TreeAudit
open Finset
noncomputable section
open scoped Classical

abbrev Word (i : ℕ) := Fin i → Bool
abbrev Cube (n : ℕ) := Finset (Fin n)
abbrev Labels (n : ℕ) := ∀ i : ℕ, Word i → Cube n

def parent {i : ℕ} (x : Word (i+1)) : Word i := fun j => x j.castSucc

structure IsLabelling (d : ℕ) {n : ℕ} (f : Labels n) : Prop where
  step : ∀ i, i < d → ∀ x : Word (i+1), f i (parent x) ⊂ f (i+1) x
  inj : ∀ i, i ≤ d → Function.Injective (f i)
  sep : ∀ i j, i < j → j ≤ d → ∀ x y, f i x ≠ f j y

def Embeds (d n : ℕ) : Prop := ∃ f : Labels n, IsLabelling d f

def G (n d : ℕ) : ℕ := ∑ k ∈ Icc d n, Nat.choose n k

theorem weight {d n : ℕ} {f : Labels n} (F : IsLabelling d f)
    (i : ℕ) (hi : i ≤ d) (x : Word i) : i ≤ (f i x).card := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega) (parent x))
      (card_lt_card (F.step i hi x)))

theorem layerUnionCard (n d : ℕ) :
    ((Icc d n).biUnion fun k => (univ : Cube n).powersetCard k).card = G n d := by
  have disjoint : (↑(Icc d n) : Set ℕ).PairwiseDisjoint
      (fun k => (univ : Cube n).powersetCard k) := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro z ha hb
    exact ne ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)
  rw [card_biUnion disjoint]
  simp only [G,card_powersetCard,card_univ,Fintype.card_fin]

theorem leaf_bound {d n : ℕ} (he : Embeds d n) : d ≤ n ∧ 2^d ≤ G n d := by
  obtain ⟨f,hf⟩ := he
  have hmax (x : Word d) : (f d x).card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (f d x)
  refine ⟨le_trans (weight hf d le_rfl (fun _ => false)) (hmax _), ?_⟩
  have sub : univ.image (f d) ⊆
      (Icc d n).biUnion (fun k => (univ : Cube n).powersetCard k) := by
    intro A hA
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    exact mem_biUnion.mpr ⟨(f d x).card, mem_Icc.mpr
      ⟨weight hf d le_rfl x, hmax x⟩, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  have hc := card_le_card sub
  rw [card_image_of_injective _ (hf.inj _ le_rfl), card_univ, layerUnionCard] at hc
  simpa only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hc

/-- At most two slots per level suffice, so both minima exist. -/
def pairLabel {d i : ℕ} (x : Word i) : Finset (Fin d × Bool) :=
  univ.filter fun p => ∃ h : p.1.val < i, x ⟨p.1.val, h⟩ = p.2

theorem mem_pair {d i : ℕ} (x : Word i) (p : Fin d × Bool) :
    p ∈ pairLabel x ↔ ∃ h : p.1.val < i, x ⟨p.1.val,h⟩ = p.2 := by
  simp only [pairLabel,mem_filter,mem_univ,true_and]

theorem pair_distinct {d i j : ℕ} (hij : i < j) (hd : j ≤ d) (x : Word i) (y : Word j) :
    pairLabel (d:=d) x ≠ pairLabel y := by
  intro eq
  let p : Fin d × Bool := (⟨i,by omega⟩, y ⟨i,hij⟩)
  have hy : p ∈ pairLabel y := (mem_pair y p).mpr ⟨hij,rfl⟩
  rw [← eq] at hy
  exact Nat.lt_irrefl i ((mem_pair x p).mp hy).choose

theorem embeds_double (d : ℕ) : Embeds d (2*d) := by
  let e : Fin d × Bool ≃ Fin (2*d) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_prod,Nat.mul_comm])
  let a := e.toEmbedding
  refine ⟨fun _ x => (pairLabel x).map a, ?_, ?_, ?_⟩
  · intro i hi x
    apply Finset.map_ssubset_map.mpr
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, pair_distinct (by omega) hi _ _⟩
    intro p hp
    obtain ⟨h, hx⟩ := (mem_pair _ p).mp hp
    exact (mem_pair x p).mpr ⟨by omega,hx⟩
  · intro i hi x y h
    have same := map_injective a h
    funext k
    let p : Fin d × Bool := (⟨k.val,lt_of_lt_of_le k.isLt hi⟩,x k)
    have hx : p ∈ pairLabel x := (mem_pair x p).mpr ⟨k.isLt,rfl⟩
    rw [same] at hx
    obtain ⟨_,he⟩ := (mem_pair y p).mp hx
    exact he.symm
  · intro i j hij hd x y he
    exact pair_distinct hij hd x y (map_injective a he)

def threshold (d : ℕ) : ℕ :=
  Nat.find (show ∃ n : ℕ, d ≤ n ∧ 2^d ≤ G n d from ⟨_,leaf_bound (embeds_double d)⟩)
def dimension (d : ℕ) : ℕ := Nat.find (show ∃ n, Embeds d n from ⟨_,embeds_double d⟩)

theorem dimension_spec (d : ℕ) : Embeds d (dimension d) :=
  Nat.find_spec (show ∃ n, Embeds d n from ⟨_,embeds_double d⟩)

theorem dimension_le {d n : ℕ} (h : Embeds d n) : dimension d ≤ n :=
  Nat.find_min' (show ∃ m, Embeds d m from ⟨_,embeds_double d⟩) h

theorem lower_bound (d : ℕ) : threshold d ≤ dimension d :=
  Nat.find_min' (show ∃ n, d ≤ n ∧ 2^d ≤ G n d from ⟨_,leaf_bound (embeds_double d)⟩)
    (leaf_bound (dimension_spec d))

theorem threshold_spec (d : ℕ) : d ≤ threshold d ∧ 2^d ≤ G (threshold d) d :=
  Nat.find_spec (show ∃ n, d ≤ n ∧ 2^d ≤ G n d from ⟨_,leaf_bound (embeds_double d)⟩)

theorem dimension_bound (d : ℕ) : dimension d ≤ 2*d := dimension_le (embeds_double d)

def OneExtra : Prop := ∀ d : ℕ, 0 < d → dimension d ≤ threshold d + 1
end
end TreeAudit

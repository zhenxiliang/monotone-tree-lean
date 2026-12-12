import TreeAudit.Distribute

/-! A6 actual targets, with the center excluded in group signals. -/
namespace TreeAudit.Route
open Finset Assemble Incidence
noncomputable section
open scoped Classical

def level (n t : ℕ) : Family n := (univ : Cube n).powersetCard t

@[simp] theorem mem_level {n t : ℕ} {A : Cube n} :
    A ∈ level n t ↔ A.card = t := by simp [level]

@[simp] theorem card_level (n t : ℕ) : (level n t).card = n.choose t := by
  simp [level,card_powersetCard]

inductive Tag (n : ℕ)
| single (S : Cube n)
| group (C : Cube n) (T : Family n)
| hall (C : Cube n)

variable {n t : ℕ} {s : Rule} {H : Cube n → ℝ}
  {F G : Family n}

namespace Tag
def due : Tag n → ℕ
  | .single S => S.card - 1
  | .group C _ => C.card
  | .hall C => C.card

def length : Tag n → ℕ
  | .single _ => 1
  | .group _ T => T.card
  | .hall _ => 0

def Allowed (r : ℕ → Rule) (rep : ℕ → Bool) (j h : ℕ) (b : Tag n) : Prop :=
  j ≤ b.due ∧ b.due ≤ h ∧
    match b with
    | .single S => 0 < S.card ∧ b.due < h ∧ (r b.due).slack < 1 ∧ 1 ≤ (r b.due).last
    | .group C T => b.due < h ∧ 2 ≤ T.card ∧ (r b.due).slack < (T.card:ℝ) ∧
        T.card ≤ (r b.due).last ∧ T ⊆ upper C
    | .hall _ => rep b.due = true

def signal (H : Cube n → ℝ) : Tag n → Cube n → ℝ
  | .single S, A => if S ∈ upper A then 1 else 0
  | .group C T, A => if A=C then 0 else ∑ S ∈ T, weight H A S
  | .hall C, A => if (A \ C).card = 1 then 1 else 0

def multiplicity (beta : ℕ) : Tag n → ℕ
  | .single S => if beta=1 then 1 else S.card
  | _ => 1

def bound (s : Rule) (g : ℕ) : Tag n → ℝ
  | .group _ _ => s.ceiling g
  | _ => 1

def barrier (s : Rule) (g : ℕ) : Tag n → ℝ
  | .single _ => ((⌊s.demand g 1 / s.ceiling g⌋₊ : ℕ) : ℝ)+1
  | .group _ T => T.card * (s.demand g T.card - s.ceiling g)
  | .hall _ => 0

def detects (s : Rule) (g : ℕ) (H : Cube n → ℝ) (G : Family n) (b : Tag n) : Prop :=
  b.barrier s g ≤ ∑ A ∈ G, b.signal H A

def handles : Tag n → Cube n → Prop
  | .single S, A => S ∈ upper A
  | .group C _, A => A=C
  | .hall _, _ => False

def liable (F : Family n) (b : Tag n) : Finset (↥F) :=
  univ.filter fun a => b.handles a.val

def owners (s : Rule) (g : ℕ) (H : Cube n → ℝ) (F G : Family n) (b : Tag n) : Finset (↥F) :=
  if b.detects s g H G then b.liable F else ∅

theorem liable_single (F : Family n) (S : Cube n) : ((single S).liable F).card ≤ S.card := by
  let D := S.powersetCard (S.card-1)
  have sub : ((single S).liable F).image Subtype.val ⊆ D := by
    refine image_subset_iff.mpr ?_
    intro A h
    have e := mem_upper.mp (show S ∈ upper A.val from (mem_filter.mp h).2)
    exact mem_powersetCard.mpr ⟨e.1,by omega⟩
  have bound := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at bound
  by_cases hS : S.card=0
  · rw [hS,Nat.le_zero,card_eq_zero]
    apply eq_empty_iff_forall_not_mem.mpr
    intro A h
    have e := mem_upper.mp (show S ∈ upper A.val from (mem_filter.mp h).2)
    omega
  · simp only [D,card_powersetCard,Nat.choose_symm (show 1 ≤ S.card by omega),
      Nat.choose_one_right] at bound
    exact bound

theorem owners_size (s : Rule) (g beta : ℕ) (H : Cube n → ℝ) (F G : Family n) (b : Tag n) :
    beta=1 ∨ (b.owners s g H F G).card ≤ b.multiplicity beta := by
  by_cases hb : beta=1
  · exact Or.inl hb
  right
  unfold owners
  split
  · cases b with
    | single S => simpa [multiplicity,hb] using liable_single F S
    | group C T =>
      apply card_le_one.mpr
      exact fun a ha b hb => Subtype.ext (Eq.trans (show a.val=C from (mem_filter.mp ha).2)
        (Eq.symm (show b.val=C from (mem_filter.mp hb).2)))
    | hall C => simp [liable,handles,multiplicity]
  · simp

theorem count_single (G : Family n) (H : Cube n → ℝ) (S : Cube n) :
    ∑ A ∈ G, (single S).signal H A ≤ (S.card:ℝ) := by
  let A := G.filter fun a => S ∈ upper a
  have eq : ∑ B ∈ G, (single S).signal H B = (A.card:ℝ) := by
    simp [signal,← sum_filter,A]
  rw [eq]
  apply Nat.cast_le.mpr
  have sub : A ⊆ S.powersetCard (S.card-1) := by
    intro B hB
    have he := mem_upper.mp (mem_filter.mp hB).2
    exact mem_powersetCard.mpr ⟨he.1,by omega⟩
  by_cases hS : S.card=0
  · rw [hS,Nat.le_zero,card_eq_zero]
    exact eq_empty_iff_forall_not_mem.mpr fun B hB => by
      have he := mem_upper.mp (mem_filter.mp hB).2
      omega
  · simpa only [card_powersetCard,Nat.choose_symm (show 1 ≤ S.card by omega),
      Nat.choose_one_right] using card_le_card sub
end Tag

namespace Kernel
variable (K : Kernel s H t) (layer : ∀ A ∈ G, A.card=t)
include K

theorem weight_single {A : Cube n} (hA : A.card=t) (S : Cube n) :
    weight H A S ≤ (Tag.single S).signal H A * s.ceiling (n-t) := by
  by_cases h : S ∈ upper A
  · simpa [Tag.signal,h] using (K.bounded A hA S).2
  · simp [weight,Tag.signal,h]

theorem group_bounds {A C : Cube n} (hA : A.card=t) {T : Family n} (hs : T ⊆ upper C) :
    0 ≤ (Tag.group C T).signal H A ∧
      (Tag.group C T).signal H A ≤ s.ceiling (n-t) := by
  rw [Tag.signal]
  have pos := s.ceiling_pos (Nat.sub_pos_of_lt K.lt)
  split
  · exact ⟨le_rfl,pos.le⟩
  · rename_i ne
    refine ⟨sum_nonneg (fun S _ => (K.bounded A hA S).1),?_⟩
    have eq : ∑ S ∈ T, weight H A S = ∑ S ∈ T ∩ upper A, weight H A S := by
      symm
      apply sum_subset inter_subset_left
      intro S h1 h2
      simp [weight,show S ∉ upper A from fun h => h2 (mem_inter.mpr ⟨h1,h⟩)]
    rw [eq]
    have count := (card_le_card (inter_subset_inter hs (Subset.refl (upper A)))).trans
      (at_most_one (Ne.symm ne))
    have bound := sum_le_card_nsmul (T ∩ upper A) (weight H A) (s.ceiling (n-t))
      (fun S _ => (K.bounded A hA S).2)
    rw [nsmul_eq_mul] at bound
    exact bound.trans (mul_le_of_le_one_left pos.le (by exact_mod_cast count))

include layer
theorem load_single (S : Cube n) :
    load H G S ≤ (∑ A ∈ G, (Tag.single S).signal H A) * s.ceiling (n-t) := by
  rw [sum_mul]
  exact sum_le_sum (fun A ha => K.weight_single (layer A ha) S)

theorem hot_single (S : Cube n) (hsl : s.slack < 1) (hot : s.demand (n-t) 1 < load H G S) :
    (Tag.single S).detects s (n-t) H G := by
  have gt := (div_lt_iff₀ (s.ceiling_pos (Nat.sub_pos_of_lt K.lt))).mpr
    (hot.trans_le (K.load_single layer S))
  let k := (G.filter fun a => S ∈ upper a).card
  have eq : ∑ A ∈ G, (Tag.single S).signal H A = (k:ℝ) := by
    simp [k,Tag.signal,← sum_filter]
  rw [eq] at gt
  rw [Tag.detects, Tag.barrier,eq, ← Nat.cast_one (R:=ℝ), ← Nat.cast_add]
  by_cases hp : 0 ≤ s.demand (n-t) 1 / s.ceiling (n-t)
  · exact Nat.cast_le.mpr ((Nat.floor_lt hp).mpr gt)
  · have h := s.limit_pos (Nat.sub_pos_of_lt K.lt)
    have rank : (1:ℝ) ≤ (Clipping.rank 1 s.last ⌈s.room⌉₊ : ℝ) := by
      exact_mod_cast (show 1 ≤ Clipping.rank 1 s.last ⌈s.room⌉₊ from by
        unfold Clipping.rank; split <;> omega)
    have dem : 0 ≤ s.demand (n-t) 1 :=
      div_nonneg (mul_nonneg h.le (by positivity)) (sub_nonneg.mpr (hsl.trans_le rank).le)
    exact False.elim (hp (div_nonneg dem (s.ceiling_pos (Nat.sub_pos_of_lt K.lt)).le))

theorem hot_group {C : Cube n} {T : Family n}
    (hot : s.demand (n-t) T.card < (∑ S ∈ T, load H G S)/(T.card:ℝ))
    (hT : 0 < T.card) : (Tag.group C T).detects s (n-t) H G := by
  have pos := s.ceiling_pos (Nat.sub_pos_of_lt K.lt)
  have localBound (A : Cube n) (hA : A ∈ G) :
      (∑ S ∈ T, weight H A S) ≤ (Tag.group C T).signal H A +
        if A=C then (T.card:ℝ)*s.ceiling (n-t) else 0 := by
    by_cases eq : A=C
    · simpa [Tag.signal,eq,nsmul_eq_mul] using
        sum_le_card_nsmul T (weight H A) (s.ceiling (n-t))
          (fun S _ => (K.bounded A (layer A hA) S).2)
    · simp [Tag.signal,eq]
  have hsum := sum_le_sum localBound
  rw [sum_add_distrib, sum_ite_eq' G C] at hsum
  have z : (if C ∈ G then (T.card:ℝ)*s.ceiling (n-t) else 0) ≤ (T.card:ℝ)*s.ceiling (n-t) :=
    by split <;> [exact le_rfl; positivity]
  unfold load at hot
  rw [lt_div_iff₀ (by positivity : (0:ℝ)<T.card),sum_comm] at hot
  rw [Tag.detects,Tag.barrier]
  linarith only [hot,hsum,z]
end Kernel
end
end TreeAudit.Route

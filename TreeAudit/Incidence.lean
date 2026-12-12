import TreeAudit.Density
import Mathlib.Data.Fintype.Powerset

/-!
A8 on the Boolean lattice. U is the whole proposed obstruction, J its retained
part, and G the designated labels. Columns always include those over U \ J too.
-/

namespace TreeAudit.Incidence

open Finset

variable {n t : ℕ}

/-- The layer just above a parent A, restricted to supersets of A. -/
def upper (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  Aᶜ.image fun x => insert x A

/-- All distinct direct successors of the proposed Hall witness. -/
def columns (U : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  U.biUnion upper

/-- The labels contributing to the center's exponent in A8. -/
def near (G : Finset (Finset (Fin n))) (C : Finset (Fin n)) :=
  G.filter fun B => (B \ C).card = 1

/-- The quantity m_S. Its definition counts containment directly. -/
def multiplicity (J : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (J.filter fun A => A ⊆ S).card

theorem card_upper (A : Finset (Fin n)) : (upper A).card = n - A.card := by
  have hinj : Set.InjOn (fun x => insert x A) (↑Aᶜ : Set (Fin n)) := by
    intro x hx y _ h
    change insert x A = insert y A at h
    have hxy : x ∈ insert y A := h ▸ mem_insert_self x A
    exact (mem_insert.mp hxy).resolve_right (mem_compl.mp hx)
  rw [upper, card_image_of_injOn hinj, card_compl, Fintype.card_fin]

theorem mem_upper {A S : Finset (Fin n)} :
    S ∈ upper A ↔ A ⊆ S ∧ S.card = A.card + 1 := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact ⟨subset_insert _ _, card_insert_of_not_mem (mem_compl.mp hx)⟩
  · rintro ⟨ha, hc⟩
    have hne : A ≠ S := by
      intro h
      rw [h] at hc
      exact Nat.ne_of_lt (Nat.lt_succ_self _) hc
    obtain ⟨x, hx, hxa⟩ := (ssubset_iff_of_subset ha).mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨ha, hne⟩)
    refine mem_image.mpr ⟨x, mem_compl.mpr hxa, eq_of_subset_of_card_le (insert_subset hx ha) ?_⟩
    rw [card_insert_of_not_mem hxa, hc]

theorem common_eq_union {A B S : Finset (Fin n)} (hne : A ≠ B)
    (h : S ∈ upper A ∩ upper B) : S = A ∪ B := by
  obtain ⟨ha, hb⟩ := mem_inter.mp h
  obtain ⟨has, hsa⟩ := mem_upper.mp ha
  obtain ⟨hbs, hsb⟩ := mem_upper.mp hb
  have hab : A ⊂ A ∪ B := by
    refine ⟨subset_union_left, fun he => hne ?_⟩
    have hba : B ⊆ A := Subset.trans subset_union_right he
    exact (eq_of_subset_of_card_le hba (Nat.le_of_succ_le_succ (hsa.symm.trans hsb).le)).symm
  refine (eq_of_subset_of_card_le (union_subset has hbs) ?_).symm
  rw [hsa]
  exact card_lt_card hab

theorem at_most_one {A B : Finset (Fin n)} (hne : A ≠ B) :
    (upper A ∩ upper B).card ≤ 1 := by
  apply card_le_one.mpr
  intro S hS T hT
  exact (common_eq_union hne hS).trans (common_eq_union hne hT).symm

theorem shared_near {A B : Finset (Fin n)} {G : Finset (Finset (Fin n))}
    (hB : B ∈ G) (hne : A ≠ B) (h : (upper A ∩ upper B).Nonempty) : B ∈ near G A := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨hem, hc⟩ := mem_upper.mp (mem_inter.mp hS).1
  refine mem_filter.mpr ⟨hB, ?_⟩
  rw [← union_sdiff_left A B, ← common_eq_union hne hS, card_sdiff hem, hc]
  exact Nat.add_sub_cancel_left _ _

variable {U J G : Finset (Finset (Fin n))}

/-- Every column has size t+1. -/
theorem column_card (layer : ∀ A ∈ U, A.card = t)
    {S : Finset (Fin n)} (hS : S ∈ columns U) : S.card = t+1 := by
  obtain ⟨A, hA, h⟩ := mem_biUnion.mp hS
  rw [(mem_upper.mp h).2, layer _ hA]

theorem load_eq_multiplicity (layer : ∀ A ∈ U, A.card = t) (hJU : J ⊆ U)
    {S : Finset (Fin n)} (hS : S ∈ columns U) :
    Density.load J upper S = (multiplicity J S : ℝ) := by
  rw [Density.load, multiplicity, natCast_card_filter]
  apply sum_congr rfl
  intro A hA
  simp only [mem_upper, column_card layer hS, layer A (hJU hA), and_true]

theorem load_sum (layer : ∀ A ∈ U, A.card = t) (hJU : J ⊆ U) :
    ∑ S ∈ columns U, Density.load J upper S = ((n - t : ℕ) : ℝ) * J.card := by
  apply Density.load_total
  · intro A hA S hS
    exact mem_biUnion.mpr ⟨A, hJU hA, hS⟩
  · intro A hA
    rw [card_upper, layer _ (hJU hA)]

/-- Each retained parent contributes exactly n-t incidences. -/
theorem incidence_count (layer : ∀ A ∈ U, A.card = t) (hJU : J ⊆ U) :
    ∑ S ∈ columns U, multiplicity J S = (n-t) * J.card := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_sum, Nat.cast_mul, ← load_sum layer hJU]
  exact sum_congr rfl fun _ hS => (load_eq_multiplicity layer hJU hS).symm

/-- Shared columns detect ordered pairs differing by one coordinate. -/
theorem ordered_pairs (layer : ∀ A ∈ U, A.card = t) (hJU : J ⊆ U) (hJG : J ⊆ G) :
    ∑ S ∈ columns U, multiplicity J S * (multiplicity J S - 1) ≤
      ∑ C ∈ J, (near G C).card := by
  have hs := Density.pair_bound J (columns U) upper (near G) (g := n - t)
    (fun i hi => by rw [card_upper, layer _ (hJU hi)])
    (fun _ _ _ _ h => at_most_one h)
    (fun _ _ _ hb h hh => shared_near (hJG hb) h hh)
  have scalar (m : ℕ) : ((m * (m-1) : ℕ) : ℝ) = (m : ℝ)^2 - (m : ℝ) := by
    cases m with
    | zero => simp
    | succ a =>
      rw [Nat.cast_mul, Nat.cast_sub (Nat.succ_pos a), Nat.cast_one]
      ring
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_sum, Nat.cast_sum]
  calc
    _ = ∑ S ∈ columns U, (Density.load J upper S ^ 2 - Density.load J upper S) := by
      apply sum_congr rfl
      intro S hS
      rw [load_eq_multiplicity layer hJU hS, scalar]
    _ ≤ _ := by
      rw [sum_sub_distrib, load_sum layer hJU]
      linarith

/-- Given A7's two scalar lower bounds for an obstruction U, the potential
over *all* t-element centers is at least the minimum candidate. Only the
lost labels U \ G need to fit the budget e. The retained family is U ∩ G. -/
theorem hallPotential (layer : ∀ A ∈ U, A.card = t) (ht : t < n)
    {e : ℕ} (loss : (U \ G).card ≤ e)
    (candidates : Finset ℝ) (hne : candidates.Nonempty)
    {a L κ : ℝ} (ha : 0 < a) (hL : 0 < L) (hle : (e : ℝ) ≤ L)
    (hu : L ≤ (U.card : ℝ)) (hr : κ * ((columns U).card : ℝ) / 2 ≤ (U.card : ℝ))
    (hvalue : (L-(e : ℝ)) * (1+a) ^
      (((n-t : ℕ) : ℝ)^2 * κ / 2 * (1-(e : ℝ)/L) - ((n-t : ℕ) : ℝ)) ∈ candidates) :
    candidates.min' hne ≤
      ∑ C ∈ (univ : Finset (Fin n)).powersetCard t, (1+a) ^ (near G C).card := by
  have lost : (U.card : ℝ) - (e : ℝ) ≤ ((U ∩ G).card : ℝ) := by
    have f : U.card ≤ e + (U ∩ G).card := by
      calc
        _ = (U \ G).card + (U ∩ G).card := (card_sdiff_add_card_inter U G).symm
        _ ≤ _ := Nat.add_le_add_right loss _
    rw [sub_le_iff_le_add, add_comm]
    exact_mod_cast f
  have col : ∀ A ∈ U, upper A ⊆ columns U := by
    intro A hA S hS
    exact mem_biUnion.mpr ⟨A, hA, hS⟩
  have hu0 : (0 : ℝ) < U.card := lt_of_lt_of_le hL hu
  have hU0 : 0 < U.card := by exact_mod_cast hu0
  obtain ⟨A,hA⟩ := card_pos.mp hU0
  have hpos : 0 < (columns U).card := by
    apply lt_of_lt_of_le _ (card_le_card (col A hA))
    rw [card_upper, layer _ hA]
    exact Nat.sub_pos_of_lt ht
  refine Density.hallLower (U ∩ G) ((univ : Finset (Fin n)).powersetCard t)
    (columns U) upper (near G) candidates hne (g := n-t) ha hL
    (Nat.cast_nonneg e) hle hu hr lost ?_ ?_ ?_ ?_ ?_ ?_ hvalue
  · intro B hB
    exact mem_powersetCard.mpr ⟨subset_univ _, layer B (mem_inter.mp hB).1⟩
  · exact_mod_cast hpos
  · exact fun B hB => col B (mem_inter.mp hB).1
  · intro B hB
    rw [card_upper, layer B (mem_inter.mp hB).1]
  · exact fun _ _ _ _ h => at_most_one h
  · exact fun _ _ _ hB h h' => shared_near (mem_inter.mp hB).2 h h'

end TreeAudit.Incidence

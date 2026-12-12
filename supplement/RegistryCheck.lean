import ListBridge

/-! Independent comparison to the public secondary formulation at
https://lefttosolve.com/p/mo-168099. This file imports no external
statement, solution, or unproved premise from that site. -/
namespace MO168099
open Finset
variable {d m n : ℕ}

def SetEmbedding (d n : ℕ) :=
  ∃ F : {v : List Bool // v.length ≤ d} ↪ Finset (Fin n),
    ∀ v b (h : v.val.length < d),
      F v ⊂ F ⟨v.val ++ [b], by simp;omega⟩

def RegistryGoal :=
  ∀ d : ℕ, ∃ n : ℕ, IsLeast {m : ℕ | 2^d ≤ ∑ i ∈ Icc d m, m.choose i} n ∧
    SetEmbedding d (n+1)

theorem sets_of_lists (h : Conditions d n) : SetEmbedding d n := by
  obtain ⟨f,inj,edge⟩ := h
  refine ⟨⟨marks ∘ f,marks_injective.comp inj⟩,?_⟩
  rintro ⟨v,hv⟩ b lt
  exact (strictly _ _).mp (edge v b lt)

theorem lists_of_sets (h : SetEmbedding d n) : Conditions d n := by
  obtain ⟨f,edge⟩ := h
  refine ⟨render ∘ f,render_injective.comp f.injective,?_⟩
  intro v b lt
  dsimp only [Function.comp_apply]
  rw [strictly,marks_render,marks_render]
  exact edge ⟨v,lt.le⟩ b lt

theorem pad (h : SetEmbedding d m) (le : m ≤ n) : SetEmbedding d n := by
  obtain ⟨f,hf⟩ := h
  let e := Fin.castLEEmb le
  refine ⟨⟨fun v => (f v).map e,(map_injective e).comp f.injective⟩,?_⟩
  exact fun v b hv => map_ssubset_map.mpr (hf v b hv)

theorem minimum_iff (d n : ℕ) :
    IsLeast {m : ℕ | 2^d ≤ ∑ i ∈ Icc d m, m.choose i} n ↔ Least (Enough d) n := by
  constructor
  · intro h
    exact ⟨(count_equivalence d n).mpr h.1,
      fun m hm => h.2 ((count_equivalence d m).mp hm)⟩
  · intro h
    exact ⟨(count_equivalence d n).mp h.1,
      fun m hm => h.2 m ((count_equivalence d m).mpr hm)⟩

theorem registry_equivalence : RegistryGoal ↔ TreeAudit.OneExtra := by
  constructor
  · intro r d _
    obtain ⟨n,least,he⟩ := r d
    have hn := unique ((minimum_iff d n).mp least) (count_min d)
    rw [hn] at he
    exact (dim_min d).2 _ (lists_of_sets he)
  · intro h d
    have le : TreeAudit.dimension d ≤ TreeAudit.threshold d + 1 := by
      rcases Nat.eq_zero_or_pos d with zero|positive
      · exact (TreeAudit.dimension_bound d).trans (by omega)
      · exact h d positive
    exact ⟨_,(minimum_iff d _).mpr (count_min d),pad (sets_of_lists (dim_min d).1) le⟩

#print axioms registry_equivalence
end MO168099

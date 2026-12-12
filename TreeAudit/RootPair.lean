import TreeAudit.TailLemmas

/-!
Every embedding of positive depth admits a first layer of singleton choices.
This works for arbitrary jumps. It lets the substitution from a two-to-one
table act on *every* ordinary tree, and hence also on its own output.
-/
namespace TreeAudit.RootPair
open Finset Tables Substitution TailLemmas

variable {n d a m : ℕ}

theorem distinct_choices {A B : Cube n} (ha : A.Nonempty) (hb : B.Nonempty)
    (hne : A ≠ B) : ∃ x ∈ A, ∃ y ∈ B, x ≠ y := by
  by_cases h : A ⊆ B
  · obtain ⟨y,hy,hn⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨h,hne⟩)
    obtain ⟨x,hx⟩ := ha
    exact ⟨x,hx,y,hy,fun e => hn (e ▸ hx)⟩
  · obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp h
    obtain ⟨y,hy⟩ := hb
    exact ⟨x,hx,y,hy,fun e => hn (e.symm ▸ hy)⟩

theorem first_slots {f : Labels n} (hf : IsLabelling (1+d) f) :
    ∃ c : Word 1 → Fin n, Function.Injective c ∧ ∀ x, c x ∈ f 1 x := by
  let x : Word 1 := fun _ => false
  let y : Word 1 := fun _ => true
  have neq : f 1 x ≠ f 1 y := by
    intro h
    have e : false = true := congrFun (hf.inj 1 (by omega) h) 0
    contradiction
  have nonempty (u : Word 1) : (f 1 u).Nonempty :=
    card_pos.mp (weight hf 1 (by omega) u)
  obtain ⟨p,hp,q,hq,ne⟩ := distinct_choices (nonempty x) (nonempty y) neq
  let c : Word 1 → Fin n := fun w => if w 0 then q else p
  have split (u : Word 1) : u=x ∨ u=y := by
    cases h : u 0
    · exact Or.inl (funext fun i => by rw [Fin.eq_zero i]; exact h)
    · exact Or.inr (funext fun i => by rw [Fin.eq_zero i]; exact h)
  refine ⟨c,?_,?_⟩
  · intro u v h
    rcases split u with rfl | rfl <;> rcases split v with rfl | rfl
    · rfl
    · exact False.elim (ne h)
    · exact False.elim (ne h.symm)
    · rfl
  · intro u
    rcases split u with rfl | rfl
    · exact hp
    · exact hq

def replace (f : Labels n) (c : Word 1 → Fin n) : Labels n
  | 0, _ => ∅
  | 1, x => {c x}
  | i+2, x => f (i+2) x

theorem replace_valid {f : Labels n} (hf : IsLabelling (1+d) f)
    (c : Word 1 → Fin n) (hc : Function.Injective c) (hit : ∀ x, c x ∈ f 1 x) :
    IsLabelling (1+d) (replace f c) := by
  constructor
  · intro i hi x
    match i with
    | 0 =>
      change (∅ : Cube n) ⊂ {c x}
      exact Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _,(singleton_ne_empty _).symm⟩
    | 1 =>
      change ({c (parent x)} : Cube n) ⊂ f 2 x
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨singleton_subset_iff.mpr ((hf.step 1 hi x).1 (hit _)), ?_⟩
      intro e
      have lo := weight hf 2 hi x
      rw [←e, card_singleton] at lo
      omega
    | i+2 => exact hf.step _ hi _
  · intro i hi u v e
    match i with
    | 0 => exact Subsingleton.elim _ _
    | 1 =>
      change ({c u} : Cube n) = {c v} at e
      exact hc (singleton_inj.mp e)
    | i+2 => exact hf.inj _ hi e
  · intro i j hij hj x y he
    match j with
    | 0 => omega
    | 1 =>
      have eq : i=0 := by omega
      subst i
      change (∅ : Cube n) = {c y} at he
      exact singleton_ne_empty _ he.symm
    | j+2 =>
      have lo := weight hf (j+2) hj y
      match i with
      | 0 =>
        change (∅ : Cube n) = f (j+2) y at he
        rw [←he,card_empty] at lo
        omega
      | 1 =>
        change ({c x} : Cube n) = f (j+2) y at he
        rw [←he,card_singleton] at lo
        omega
      | i+2 => exact hf.sep _ _ hij hj x y he

theorem one_pair_of_embedding (E : Embeds (1+d) n) : HasPairs n 1 d := by
  obtain ⟨f,hf⟩ := E
  obtain ⟨c,hc,hit⟩ := first_slots hf
  exact singleton_pair (replace_valid hf c hc hit) (fun x => card_singleton (c x))

/-- Save two coordinates against a tail of positive depth, consuming one
of its levels. No assumption on a tail's first layer or root is needed. -/
theorem compress (T : Table a n) (ht : T.Cap 2)
    (E : Embeds (1+d) (2+m)) : Embeds (a+d) (n+m) :=
  pair_step T ht (one_pair_of_embedding E)

end TreeAudit.RootPair

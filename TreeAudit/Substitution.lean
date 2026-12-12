import TreeAudit.Layouts

/-!
Turning a literal prescribed layer, or an arbitrary embedding with no
prescribed pairs, into the templates of D5. These are proofs about all
labels of the corresponding trees. No external certificate is used.
-/

namespace TreeAudit.Substitution

open Finset Join Tables Layouts

variable {a b n m s p q r h : ℕ}

theorem root_subset {f : Labels n} (hf : IsLabelling h f) (i : ℕ) (hi : i ≤ h) (x : Word i) :
    f 0 (fun _ => false) ⊆ f i x := by
  induction i with
  | zero =>
    rw [show x = (fun _ => false) from Subsingleton.elim _ _]
  | succ k ih =>
    exact (ih (by omega) (parent x)).trans (hf.step k hi x).1

def normalize (f : Labels n) : Labels n := fun i x => f i x \ f 0 (fun _ => false)

theorem normalize_valid {f : Labels n} (hf : IsLabelling h f) :
    IsLabelling h (normalize f) := by
  have restore {i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) (x : Word i) (y : Word j)
      (e : normalize f i x = normalize f j y) : f i x = f j y := by
    have eq := congrArg (fun B => B ∪ f 0 (fun _ => false)) e
    simpa only [normalize,sdiff_union_of_subset (root_subset hf i hi x),
      sdiff_union_of_subset (root_subset hf j hj y)] using eq
  constructor
  · intro i hi x
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨sdiff_subset_sdiff (hf.step i hi x).1 (Subset.refl _),
       fun h => hf.sep i _ (Nat.lt_succ_self i) hi _ _ (restore hi.le hi _ _ h)⟩
  · exact fun i hi x y h => hf.inj i hi (restore hi hi x y h)
  · exact fun i j hij hj x y h => hf.sep i j hij hj x y (restore (hij.le.trans hj) hj _ _ h)

/-- The precise predicate needed of a paired template in a binary table.
The layer p must be given by p disjoint pairs with their respective choices. -/
def HasPairs (s p h : ℕ) : Prop :=
  ∃ (f : Labels s) (coord : Fin p × Bool → Fin s),
    IsLabelling (p+h) f ∧ Function.Injective coord ∧
    ∀ u : Word p, f p u = univ.image (fun i => coord (i,u i))

theorem HasPairs.embeds (hp : HasPairs s p h) : Embeds (p+h) s := by
  obtain ⟨f,_,hf,_⟩ := hp
  exact ⟨f,hf⟩

/-- The unused coordinates can be numbered in any order. -/
theorem HasPairs.template (hp : HasPairs s p h) (size : s = p+p+q+r) :
    Nonempty (Template s p q r h) := by
  obtain ⟨f,coord,hf,hinj,hstart⟩ := hp
  let slots := univ.image coord
  let spare := slotsᶜ
  have num : slots.card = p+p := by
    simp only [slots,card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Nat.mul_two]
  have nspare : Fintype.card ↥spare = q+r := by
    rw [Fintype.card_coe]
    unfold spare
    rw [card_compl,Fintype.card_fin,num]
    omega
  let e : Fin (q+r) ≃ ↥spare := (Fintype.equivFinOfCardEq nspare).symm
  have free (u : Word p) (i : Fin (q+r)) : (e i).val ∉ f p u := by
    rw [hstart]
    intro he
    obtain ⟨k,_,hk⟩ := mem_image.mp he
    exact (mem_compl.mp (e i).property) (mem_image.mpr ⟨_,mem_univ _,hk⟩)
  refine ⟨{
    pair := fun i b => coord (i,b)
    single := fun i => (e (i.castAdd r)).val
    free := fun i => (e (i.natAdd q)).val
    size := size
    cover := ?_
    lab := f
    valid := hf
    start_pair := ?_
    start_single := fun u i => free u _
    start_free := fun u i => free u _
  }⟩
  · intro z
    by_cases hz : z ∈ slots
    · obtain ⟨⟨i,b⟩,_,he⟩ := mem_image.mp hz
      exact Or.inl ⟨i,b,he⟩
    · obtain ⟨k,hk⟩ := e.surjective ⟨z,mem_compl.mpr hz⟩
      have v : (e k).val = z := congrArg Subtype.val hk
      right
      revert v
      refine Fin.addCases (motive := fun k => (e k).val = z →
        (∃ i : Fin q, (e (i.castAdd r)).val = z) ∨
          (∃ i : Fin r, (e (i.natAdd q)).val = z)) ?_ ?_ k
      · exact fun i h => Or.inl ⟨i,h⟩
      · exact fun i h => Or.inr ⟨i,h⟩
  · intro u i b
    rw [hstart,mem_image]
    constructor
    · rintro ⟨k,_,hk⟩
      obtain ⟨hki,he⟩ := Prod.mk.inj (hinj hk)
      subst k
      exact he.symm
    · rintro rfl
      exact ⟨i,mem_univ _,rfl⟩

theorem no_pairs (E : Embeds h s) : HasPairs s 0 h := by
  obtain ⟨f,hf⟩ := E
  refine ⟨normalize f,fun z => Fin.elim0 z.1,?_,?_,?_⟩
  · rw [Nat.zero_add]
    exact normalize_valid hf
  · intro x
    exact Fin.elim0 x.1
  · intro u
    rw [show u = (fun _ => false) from Subsingleton.elim _ _]
    simp [normalize]

theorem plain_two (T : Table a n) (S : Table b m) (ht : T.Cap 1) (hs : S.Cap 1)
    (E : Embeds h (2+r)) : Embeds (a+b+h) (n+m+r) := by
  obtain ⟨D⟩ := (no_pairs E).template (q:=2) (r:=r) rfl
  exact two_bits T S ht hs D

theorem plain_one (T : Table a n) (S : Table b m) (ht : T.Cap 2) (hs : S.Cap 2)
    (E : Embeds h (1+r)) : Embeds (a+b+h) (n+m+r) := by
  obtain ⟨D⟩ := (no_pairs E).template (q:=1) (r:=r) rfl
  exact shared_bit T S ht hs D

theorem one_pair (T : Table a n) (S : Table b m) (ht : T.Cap 1) (hs : S.Cap 2)
    (E : HasPairs (3+r) 1 h) : Embeds (a+b+h) (n+m+r) := by
  obtain ⟨D⟩ := E.template (q:=1) (r:=r) rfl
  exact bit_pair T S ht hs D

theorem both_pairs (T : Table a n) (S : Table b m) (ht : T.Cap 2) (hs : S.Cap 2)
    (E : HasPairs (4+r) 2 h) : Embeds (a+b+h) (n+m+r) := by
  obtain ⟨D⟩ := E.template (q:=0) (r:=r) rfl
  exact two_pairs T S ht hs D

end TreeAudit.Substitution

import TreeAudit.Join
import TreeAudit.Assemble

/-!
D2. The hypotheses below concern actual labels, not hashes or checker results.
Every old leaf is indexed by its full word. A fiber of cardinality at most two
admits an index in Bool. That index can be stored by the other block.
-/
namespace TreeAudit.Tables

open Finset Join

variable {a b n m i j : ℕ}

/-- Every label up to and including the final layer has weight its depth. -/
structure UnitTree (a n : ℕ) where
  lab : Labels n
  valid : IsLabelling a lab
  unit : ∀ i, i ≤ a → ∀ x, (lab i x).card = i

/-- The per-leaf strict extensions in D2. -/
structure Table (a n : ℕ) extends UnitTree a n where
  raiseLeaf : Word a → Cube n
  strict : ∀ x, lab a x ⊂ raiseLeaf x

/-- The actual cardinality condition on fibers of the extension map. -/
def Table.Cap (T : Table a n) (c : ℕ) : Prop :=
  ∀ z : Cube n, (univ.filter fun x => T.raiseLeaf x = z).card ≤ c

theorem Table.injective (T : Table a n) (h : T.Cap 1) :
    Function.Injective T.raiseLeaf := by
  intro x y eq
  exact card_le_one.mp (h (T.raiseLeaf y)) _
    (mem_filter.mpr ⟨mem_univ _, eq⟩) _ (mem_filter.mpr ⟨mem_univ _, rfl⟩)

theorem Table.cap_one (T : Table a n) (h : Function.Injective T.raiseLeaf) : T.Cap 1 := by
  intro z
  apply card_le_one.mpr
  intro x hx y hy
  exact h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

/-- A color recorded inside a fiber. No canonical ordering of the fiber is needed. -/
structure Index (T : Table a n) where
  tag : Word a → Bool
  unique : ∀ {x y}, T.raiseLeaf x = T.raiseLeaf y → tag x = tag y → x = y

noncomputable def Table.number (T : Table a n) (h : T.Cap 2) : Index T := by
  let e : ∀ z, {x // T.raiseLeaf x = z} ↪ Bool := fun z =>
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_bool, Fintype.card_subtype]; exact h z))
  refine ⟨fun x => e (T.raiseLeaf x) ⟨x, rfl⟩, ?_⟩
  intro x y he hxy
  have hh (z : Cube n) (hx : T.raiseLeaf x = z) :
      e (T.raiseLeaf x) ⟨x,rfl⟩ = e z ⟨x,hx⟩ := by subst z; rfl
  change e (T.raiseLeaf x) ⟨x,rfl⟩ = e (T.raiseLeaf y) ⟨y,rfl⟩ at hxy
  rw [hh _ he] at hxy
  exact congrArg Subtype.val ((e _).injective hxy)

def Table.bit (T : Table a n) (x : Word a) (u : Bool) : Cube n :=
  if u then T.raiseLeaf x else T.lab a x

theorem Table.bit_false (T : Table a n) (x : Word a) : T.bit x false = T.lab a x := rfl
theorem Table.bit_true (T : Table a n) (x : Word a) : T.bit x true = T.raiseLeaf x := rfl

theorem Table.bit_mono (T : Table a n) (x : Word a) {u v : Bool} (h : u = true → v = true) :
    T.bit x u ⊆ T.bit x v := by
  cases u <;> cases v
  · exact Subset.refl _
  · exact (T.strict x).1
  · contradiction
  · exact Subset.refl _

theorem Table.bit_flag (T : Table a n) {x y : Word a} {u v : Bool}
    (h : T.bit x u = T.bit y v) : u = v := by
  have height (w : Word a) : a < (T.raiseLeaf w).card := by
    simpa only [T.unit _ le_rfl] using card_lt_card (T.strict w)
  cases u <;> cases v
  · rfl
  · have lt := height y
    change T.lab a x = T.raiseLeaf y at h
    rw [←h,T.unit _ le_rfl] at lt
    exact False.elim (Nat.lt_irrefl _ lt)
  · have lt := height x
    change T.raiseLeaf x = T.lab a y at h
    rw [h,T.unit _ le_rfl] at lt
    exact False.elim (Nat.lt_irrefl _ lt)
  · rfl

theorem Index.bit_inj {T : Table a n} (I : Index T) {x y : Word a} {u v : Bool}
    (h : T.bit x u = T.bit y v) (ht : I.tag x = I.tag y) : x = y := by
  obtain rfl := T.bit_flag h
  cases u
  · exact T.valid.inj _ le_rfl h
  · exact I.unique h ht

theorem Table.bit_inj (T : Table a n) (hc : T.Cap 1) {x y : Word a} {u v : Bool}
    (h : T.bit x u = T.bit y v) : x = y := by
  obtain rfl := T.bit_flag h
  cases u
  · exact T.valid.inj _ le_rfl h
  · exact T.injective hc h

theorem blocks_mono {A A' : Cube n} {B B' : Cube m}
    (hA : A ⊆ A') (hB : B ⊆ B') : blocks A B ⊆ blocks A' B' :=
  map_subset_map.mpr (disjSum_mono hA hB)

theorem blocks_card (A : Cube n) (B : Cube m) :
    (blocks A B).card = A.card + B.card := by
  rw [blocks,card_map,card_disjSum]

def UnitTree.concat (T : UnitTree a n) (S : UnitTree b m) : UnitTree (a+b) (n+m) where
  lab := joined a T.lab S.lab
  valid := Join.isLabelling T.valid S.valid
  unit := by
    intro i hi x
    unfold joined
    rw [blocks_card,T.unit _ (min_le_right _ _),S.unit _ (by omega)]
    omega

theorem UnitTree.final (T : UnitTree a n) (S : UnitTree b m) (x : Word (a+b)) :
    (T.concat S).lab (a+b) x = blocks (T.lab a (first a b x)) (S.lab b (last a b x)) :=
  late _ _ _ _ _

theorem words_ext {x y : Word (a+b)}
    (hl : first a b x = first a b y) (hr : last a b x = last a b y) : x = y := by
  funext k
  exact Fin.addCases (motive := fun z => x z = y z)
    (fun t => congrFun hl t) (fun t => congrFun hr t) k

/-- A one-step extension of the entire concatenated tree. -/
def child (T : Table a n) (S : Table b m) (I : Index S)
    (x : Word a) (y : Word b) (u : Bool) : Cube (n+m) :=
  blocks (T.bit x (if u then I.tag y else true)) (S.bit y u)

theorem child_inj (T : Table a n) (S : Table b m) (I : Index S) (hc : T.Cap 1)
    {x x' : Word a} {y y' : Word b} {u u' : Bool}
    (h : child T S I x y u = child T S I x' y' u') :
    x = x' ∧ y = y' ∧ u = u' := by
  obtain ⟨hl,hr⟩ := blocks_eq.mp h
  obtain rfl := S.bit_flag hr
  refine ⟨T.bit_inj hc hl, ?_,rfl⟩
  cases u
  · exact S.valid.inj _ le_rfl hr
  · exact I.bit_inj hr (T.bit_flag hl)

theorem child_strict (T : Table a n) (S : Table b m) (I : Index S)
    (x : Word a) (y : Word b) (u : Bool) :
    blocks (T.lab a x) (S.lab b y) ⊂ child T S I x y u := by
  cases u
  · exact left_strict _ (T.strict x)
  · apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨blocks_mono (T.bit_mono x (u := false) (by simp)) (S.strict y).1, ?_⟩
    exact fun h => (Finset.ssubset_iff_subset_ne.mp (S.strict y)).2 (blocks_eq.mp h).2

/-- D2. The first extension must be injective. The second may be two-to-one. -/
theorem shared_last (T : Table a n) (S : Table b m) (hT : T.Cap 1) (hS : S.Cap 2) :
    Embeds (a+b+1) (n+m) := by
  let I := S.number hS
  let K := T.toUnitTree.concat S.toUnitTree
  let z : Word (a+b+1) → Cube (n+m) := fun x =>
    child T S I (first a b (parent x)) (last a b (parent x)) (x (Fin.last (a+b)))
  have hstep (x : Word (a+b+1)) : K.lab (a+b) (parent x) ⊂ z x := by
    rw [show K.lab (a+b) (parent x) = _ from T.toUnitTree.final S.toUnitTree (parent x)]
    exact child_strict _ _ _ _ _ _
  have hinj : Function.Injective z := by
    intro x y h
    obtain ⟨hl,hr,he⟩ := child_inj T S I hT h
    have hp : Fin.init (α := fun _ => Bool) x = Fin.init (α := fun _ => Bool) y := words_ext hl hr
    exact (Fin.snoc_init_self (α:=fun _ => Bool) x).symm.trans
      ((congrArg₂ (fun t u => Fin.snoc (α:=fun _ => Bool) t u) hp he).trans
        (Fin.snoc_init_self (α:=fun _ => Bool) y))
  exact ⟨Assemble.atNext K.lab z, Assemble.extend K.valid K.unit hinj hstep⟩

end TreeAudit.Tables

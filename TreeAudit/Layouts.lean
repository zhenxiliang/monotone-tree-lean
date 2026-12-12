import TreeAudit.Device

/-!
D5. A template consists of an actual embedding with p prescribed initial
pairs, q single coordinates and r ordinary coordinates. After the first p
steps it suffices to record which pairs are full, which singles are present
and the ordinary coordinates, provided the starting bit is known at every
pair that is not full.
-/

namespace TreeAudit.Layouts

open Finset Join Graft Tables Device

variable {a b n m s p q r h : ℕ}

/-- Any ordering of the slots is allowed. The cardinality equation and
coverage ensure that the listed coordinates exhaust the ambient dimension. -/
structure Layout (s p q r : ℕ) where
  pair : Fin p → Bool → Fin s
  single : Fin q → Fin s
  free : Fin r → Fin s
  size : s = p+p+q+r
  cover : ∀ z : Fin s, (∃ i b, pair i b = z) ∨ (∃ i, single i = z) ∨ (∃ i, free i = z)

namespace Layout

def pairs (L : Layout s p q r) (A : Cube s) : Word p :=
  fun i => decide (L.pair i false ∈ A ∧ L.pair i true ∈ A)

def bits (L : Layout s p q r) (A : Cube s) : Word q :=
  fun i => decide (L.single i ∈ A)

def payload (L : Layout s p q r) (A : Cube s) : Cube r :=
  univ.filter fun i => L.free i ∈ A

def live (L : Layout s p q r) (u : Word p) (A : Cube s) : Prop :=
  ∀ i, L.pair i (u i) ∈ A

theorem pairs_iff (L : Layout s p q r) (A : Cube s) (i : Fin p) :
    L.pairs A i = true ↔ L.pair i false ∈ A ∧ L.pair i true ∈ A :=
  decide_eq_true_iff

theorem bits_iff (L : Layout s p q r) (A : Cube s) (i : Fin q) :
    L.bits A i = true ↔ L.single i ∈ A := decide_eq_true_iff

theorem payload_iff (L : Layout s p q r) (A : Cube s) (i : Fin r) :
    i ∈ L.payload A ↔ L.free i ∈ A := by
  simp [payload]

theorem pair_mem (L : Layout s p q r) {u : Word p} {A : Cube s}
    (act : L.live u A) (i : Fin p) (b : Bool) :
    L.pair i b ∈ A ↔ L.pairs A i = true ∨ b = u i := by
  rw [L.pairs_iff]
  have hx := act i
  cases he : u i <;> rw [he] at hx <;> cases b <;> simp [hx]

theorem reconstruct (L : Layout s p q r) {u v : Word p} {A B : Cube s}
    (ha : L.live u A) (hb : L.live v B) (hp : L.pairs A = L.pairs B)
    (hs : L.bits A = L.bits B) (hr : L.payload A = L.payload B)
    (uncovered : ∀ i, L.pairs A i = false → u i = v i) : A = B := by
  ext z
  rcases L.cover z with ⟨i,b,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [L.pair_mem ha,L.pair_mem hb,←hp]
    cases hx : L.pairs A i
    · rw [uncovered i hx]
    · simp
  · rw [← L.bits_iff, ← L.bits_iff, hs]
  · rw [← L.payload_iff, ← L.payload_iff, hr]

/-- Translate one template label, using leaf x to store flags in the old
coordinates. Ordinary payload coordinates occupy r fresh positions. -/
def encode (L : Layout s p q r) (T : Encoder a n p q) (x : Word a)
    (A : Cube s) : Cube (n+r) :=
  blocks (T.emit x (L.pairs A) (L.bits A)) (L.payload A)

theorem encode_eq (L : Layout s p q r) (T : Encoder a n p q) {x y : Word a}
    {A B : Cube s} (ha : L.live (T.tag x) A) (hb : L.live (T.tag y) B)
    (he : L.encode T x A = L.encode T y B) :
    A = B ∧ (T.tag x = T.tag y → x=y) := by
  obtain ⟨hl,hr⟩ := blocks_eq.mp he
  obtain ⟨hp,hs⟩ := T.flags hl
  exact ⟨L.reconstruct ha hb hp hs hr (T.exposed hl),T.recover hl⟩

theorem encode_step (L : Layout s p q r) (T : Encoder a n p q) {x : Word a}
    {A B : Cube s} (ha : L.live (T.tag x) A) (hb : L.live (T.tag x) B)
    (h : A ⊂ B) : L.encode T x A ⊂ L.encode T x B := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,fun he =>
    (Finset.ssubset_iff_subset_ne.mp h).2 (L.encode_eq T ha hb he).1⟩
  apply blocks_mono
  · apply T.mono
    · intro i hi
      obtain ⟨h₁,h₂⟩ := (L.pairs_iff A i).mp hi
      exact (L.pairs_iff B i).mpr ⟨h.1 h₁,h.1 h₂⟩
    · exact fun i hi => (L.bits_iff B i).mpr (h.1 ((L.bits_iff A i).mp hi))
  · exact fun i hi => (L.payload_iff B i).mpr (h.1 ((L.payload_iff A i).mp hi))

end Layout

/-- Only the labels at depth p are prescribed. The tree can jump on later
levels. At depth p it must have precisely the p indicated singleton choices. -/
structure Template (s p q r h : ℕ) extends Layout s p q r where
  lab : Labels s
  valid : IsLabelling (p+h) lab
  start_pair : ∀ u i b, pair i b ∈ lab p u ↔ b = u i
  start_single : ∀ u i, single i ∉ lab p u
  start_free : ∀ u i, free i ∉ lab p u

namespace Template

theorem start (D : Template s p q r h) (u : Word p) :
    D.pairs (D.lab p u) = blank p ∧ D.bits (D.lab p u) = blank q ∧
    D.payload (D.lab p u) = ∅ := by
  refine ⟨?_,?_,?_⟩
  · funext i
    apply Bool.eq_iff_iff.mpr
    rw [D.pairs_iff,D.start_pair,D.start_pair]
    cases u i <;> simp [blank]
  · funext i
    apply Bool.eq_iff_iff.mpr
    rw [D.bits_iff]
    simp [blank, D.start_single]
  · ext i
    rw [D.payload_iff]
    simp [D.start_free]

theorem active (D : Template s p q r h) (u : Word p)
    (i : ℕ) (hi : i ≤ h) (v : Word i) : D.live u (D.lab (p+i) (cat u v)) := by
  induction i with
  | zero =>
    have e : cat u v = u := by
      exact first_cat u v
    rw [e]
    exact fun z => (D.start_pair u z _).mpr rfl
  | succ i ih =>
    have sub := D.valid.step (p+i) (by omega) (cat (a:=p) (b:=i+1) u v)
    rw [cat_parent] at sub
    exact fun z => sub.1 (ih (by omega) (parent v) z)

/-- Embed the prefix into the enlarged cube with all fresh coordinates empty. -/
def padded (P : UnitTree a n) (r : ℕ) : UnitTree a (n+r) where
  lab := fun i x => blocks (P.lab i x) ∅
  valid := by
    constructor
    · intro i hi x
      exact left_strict _ (P.valid.step i hi x)
    · intro i hi x y e
      exact P.valid.inj i hi (blocks_eq.mp e).1
    · intro i j hij hj x y e
      exact P.valid.sep i j hij hj x y (blocks_eq.mp e).1
  unit := by
    intro i hi x
    rw [blocks_card,P.unit i hi,card_empty,Nat.add_zero]

/-- For each old leaf select the suffix under the branch dictated by its tag.
Decoding the template label recovers the tag via the template's own
injectivity before asking the device to recover the old leaf. -/
def attach (D : Template s p q r h) (T : Encoder a n p q) :
    Forest (padded T.toUnitTree r) h where
  tail := fun x i y => D.encode T x (D.lab (p+i) (cat (T.tag x) y))
  root := by
    intro x y
    have e : cat (T.tag x) y = T.tag x := first_cat _ _
    have st := D.start (T.tag x)
    change D.encode T x (D.lab p (cat (T.tag x) y)) = blocks (T.lab a x) ∅
    rw [e,Layout.encode,st.1,st.2.1,st.2.2,T.zero]
  step := by
    intro i hi x y
    apply D.encode_step T (D.active _ _ hi.le _) (D.active _ _ hi _)
    have edge := D.valid.step (p+i) (by omega) (cat (a:=p) (b:=i+1) (T.tag x) y)
    rw [cat_parent] at edge
    exact edge
  inj := by
    intro i hi x x' y y' eq
    obtain ⟨same,leaf⟩ := D.encode_eq T (D.active _ _ hi _) (D.active _ _ hi _) eq
    have both := cat_inj (D.valid.inj (p+i) (by omega) same)
    exact ⟨leaf both.1,both.2⟩
  sep := by
    intro i j hij hj x x' y y' eq
    have same := (D.encode_eq T (D.active _ _ (hij.le.trans hj) _) (D.active _ _ hj _) eq).1
    exact D.valid.sep (p+i) (p+j) (by omega) (by omega) _ _ same

/-- D5 in full generality for an arbitrary number of pairs and bits. -/
theorem substitute (D : Template s p q r h) (T : Encoder a n p q) :
    Embeds (a+h) (n+r) := (D.attach T).embeds

end Template

/-- Two ordinary bits replaced independently by two injective extensions. -/
theorem two_bits (T : Table a n) (S : Table b m) (ht : T.Cap 1) (hs : S.Cap 1)
    (D : Template s 0 2 r h) : Embeds (a+b+h) (n+m+r) :=
  D.substitute (parallel (single T ht) (single S hs))

/-- A single bit shared by two tables of multiplicity at most two. -/
theorem shared_bit (T : Table a n) (S : Table b m) (ht : T.Cap 2) (hs : S.Cap 2)
    (D : Template s 0 1 r h) : Embeds (a+b+h) (n+m+r) :=
  D.substitute (single (shared T S (T.number ht) (S.number hs))
    (shared_cap _ _ _ _))

/-- One independent bit and one already-started pair. -/
theorem bit_pair (T : Table a n) (S : Table b m) (ht : T.Cap 1) (hs : S.Cap 2)
    (D : Template s 1 1 r h) : Embeds (a+b+h) (n+m+r) :=
  D.substitute (parallel (single T ht) (paired S (S.number hs)))

/-- Two already-started pairs can be replaced by two indexed tables. -/
theorem two_pairs (T : Table a n) (S : Table b m) (ht : T.Cap 2) (hs : S.Cap 2)
    (D : Template s 2 0 r h) : Embeds (a+b+h) (n+m+r) :=
  D.substitute (parallel (paired T (T.number ht)) (paired S (S.number hs)))

end TreeAudit.Layouts

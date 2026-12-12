import TreeAudit.Tree

/-! Direct formulation on binary strings. The vertex type includes every
word up to length d. An edge may turn any positive number of zeros to ones. -/
namespace TreeAudit.Original
open Finset

structure Vertex (d : ℕ) where
  depth : ℕ
  bound : depth ≤ d
  word : Word depth

variable {d n m i : ℕ}

def Rises (x y : Word n) : Prop :=
  (∀ k, x k = true → y k = true) ∧ ∃ k, x k = false ∧ y k = true

def MonotoneEmbedding (d n : ℕ) : Prop :=
  ∃ f : Vertex d → Word n, Function.Injective f ∧
    ∀ (i : ℕ) (hi : i < d) (x : Word (i+1)),
      Rises (f ⟨i,hi.le,parent x⟩) (f ⟨i+1,hi,x⟩)

def bits (s : Cube n) : Word n := fun k => decide (k ∈ s)
def support (x : Word n) : Cube n := univ.filter fun k => x k = true

theorem belongs (x : Word n) (k : Fin n) : k ∈ support x ↔ x k = true := by
  simp [support]

theorem bits_support (x : Word n) : bits (support x) = x := by
  funext k
  simp [bits,belongs]

theorem support_bits (s : Cube n) : support (bits s) = s := by
  ext k
  simp [belongs,bits]

theorem rises_iff (x y : Word n) :
    Rises x y ↔ support x ⊂ support y := by
  constructor
  · rintro ⟨h,k,hx,hy⟩
    refine ⟨fun i hi => (belongs _ _).mpr (h i ((belongs _ _).mp hi)),?_⟩
    intro rev
    have eq := (belongs x k).mp (rev ((belongs y k).mpr hy))
    simp [hx] at eq
  · intro h
    obtain ⟨k,hy,hx⟩ := exists_of_ssubset h
    refine ⟨fun i hi => (belongs y i).mp (h.1 ((belongs x i).mpr hi)),
      k,?_,(belongs y k).mp hy⟩
    exact Bool.eq_false_iff.mpr (fun hit => hx ((belongs x k).mpr hit))

theorem from_labels (he : Embeds d n) : MonotoneEmbedding d n := by
  obtain ⟨f,h⟩ := he
  let F : Vertex d → Word n := fun v => bits (f v.depth v.word)
  refine ⟨F,?_,?_⟩
  · rintro ⟨i,hi,x⟩ ⟨j,hj,y⟩ eq
    have same : f i x = f j y := by
      simpa only [F,support_bits] using congrArg support eq
    have ij : i=j := by
      rcases lt_trichotomy i j with lt|eq'|gt
      · exact False.elim (h.sep _ _ lt hj x y same)
      · exact eq'
      · exact False.elim (h.sep _ _ gt hi y x same.symm)
    subst j
    have xy := h.inj _ hi same
    subst y
    rfl
  · intro i hi x
    rw [rises_iff]
    simpa only [F,support_bits] using h.step _ hi x

theorem to_labels (he : MonotoneEmbedding d n) : Embeds d n := by
  obtain ⟨f,inj,edge⟩ := he
  let g : Labels n := fun j x => if h : j ≤ d then support (f ⟨j,h,x⟩) else ∅
  have same {j k : ℕ} (hj : j ≤ d) (hk : k ≤ d) (x : Word j) (y : Word k)
      (eq : g j x = g k y) : (⟨j,hj,x⟩ : Vertex d) = ⟨k,hk,y⟩ := by
    apply inj
    simpa only [g,dif_pos hj,dif_pos hk,bits_support] using congrArg bits eq
  refine ⟨g,?_,?_,?_⟩
  · intro j hj x
    simpa only [g,dif_pos hj.le,dif_pos (show j+1 ≤ d from hj)] using (rises_iff _ _).mp (edge _ hj x)
  · intro j hj x y eq
    have e := same hj hj x y eq
    cases e
    rfl
  · intro i j lt hj x y eq
    exact lt.ne (congrArg Vertex.depth (same (lt.le.trans hj) hj x y eq))

theorem embedding_iff (d n : ℕ) : MonotoneEmbedding d n ↔ Embeds d n :=
  ⟨to_labels,from_labels⟩

theorem extend (he : Embeds d n) (le : n ≤ m) : Embeds d m := by
  obtain ⟨f,h⟩ := he
  let e := Fin.castLEEmb le
  refine ⟨fun j x => (f j x).map e,?_,?_,?_⟩
  · exact fun j hj x => map_ssubset_map.mpr (h.step j hj x)
  · exact fun j hj _ _ e' => h.inj j hj (map_injective e e')
  · exact fun i j ij hj x y e' => h.sep i j ij hj x y (map_injective e e')

/-- Statement entirely in terms of strings and a binomial count. -/
def Conjecture : Prop :=
  ∀ (d n : ℕ), 0 < d → d ≤ n →
    2^d ≤ ∑ k ∈ Icc d n, Nat.choose n k → MonotoneEmbedding d (n+1)

theorem equivalent : OneExtra ↔ Conjecture := by
  constructor
  · intro h d n hd hdn cap
    have ht : threshold d ≤ n :=
      Nat.find_min' (show ∃ v, d ≤ v ∧ 2^d ≤ G v d from
        ⟨_,leaf_bound (embeds_double d)⟩) ⟨hdn,cap⟩
    exact from_labels (extend (dimension_spec d) ((h d hd).trans (Nat.succ_le_succ ht)))
  · intro h d hd
    obtain ⟨le,cap⟩ := threshold_spec d
    exact dimension_le (to_labels (h _ _ hd le cap))

theorem necessary (h : MonotoneEmbedding d n) :
    d ≤ n ∧ 2^d ≤ ∑ k ∈ Icc d n, Nat.choose n k := leaf_bound (to_labels h)

end TreeAudit.Original

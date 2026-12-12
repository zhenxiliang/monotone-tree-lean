import ListModel

namespace MO168099
open Finset
variable {d n i : ℕ}

def atDepth (h : i ≤ d) (x : TreeAudit.Word i) : Node d :=
  ⟨List.ofFn x,by simpa using h⟩

def asLabels (f : Node d → Label n) : TreeAudit.Labels n :=
  fun i x => if h : i ≤ d then marks (f (atDepth h x)) else ∅

theorem asLabels_eq (f : Node d → Label n) (h : i ≤ d) (x : TreeAudit.Word i) :
    asLabels f i x = marks (f (atDepth h x)) := by
  rw [asLabels,dif_pos h]

theorem to_package (he : Conditions d n) : TreeAudit.Embeds d n := by
  obtain ⟨f,hf,edge⟩ := he
  refine ⟨asLabels f,?_,?_,?_⟩
  · intro i hi x
    rw [asLabels_eq f hi.le,asLabels_eq f (show i+1 ≤ d from hi),← strictly]
    let xs := List.ofFn (TreeAudit.parent x)
    let b := x (Fin.last i)
    have hs : xs.length < d := by simpa [xs] using hi
    have eq : atDepth hi x = (⟨xs ++ [b],by simp [xs];omega⟩ : Node d) := by
      apply Subtype.ext
      exact (List.ofFn_succ' x).trans List.concat_eq_append
    rw [eq]
    exact edge xs b hs
  · intro i hi x y eq
    rw [asLabels_eq f hi,asLabels_eq f hi] at eq
    exact List.ofFn_injective (congrArg Subtype.val (hf (marks_injective eq)))
  · intro i j hij hj x y eq
    rw [asLabels_eq f (hij.le.trans hj),asLabels_eq f hj] at eq
    have e : List.ofFn x = List.ofFn y := congrArg Subtype.val (hf (marks_injective eq))
    have same := congrArg List.length e
    rw [List.length_ofFn,List.length_ofFn] at same
    exact hij.ne same

def asLists (d : ℕ) (f : TreeAudit.Labels n) (v : Node d) : Label n :=
  render (f v.val.length v.val.get)

theorem at_eq (f : TreeAudit.Labels n) (h : i ≤ d) (x : TreeAudit.Word i) :
    asLists d f (atDepth h x) = render (f i x) := by
  have transport (l : List Bool) (a : l.length = i) :
      f l.length l.get = f i (readAt i l a) := by
    subst i
    rfl
  unfold asLists atDepth
  dsimp only
  rw [transport _ (List.length_ofFn (f:=x)),decode]

theorem from_package (he : TreeAudit.Embeds d n) : Conditions d n := by
  obtain ⟨f,h⟩ := he
  refine ⟨asLists d f,?_,?_⟩
  · rintro ⟨xs,hx⟩ ⟨ys,hy⟩ eq
    have same : f xs.length xs.get = f ys.length ys.get := render_injective eq
    rcases lt_trichotomy xs.length ys.length with lt|e|gt
    · exact False.elim (h.sep _ _ lt hy _ _ same)
    · apply Subtype.ext
      change xs=ys
      have tr (i) (w : List Bool) (hw : w.length=i) :
          f w.length w.get = f i (readAt i w hw) := by
        subst i; rfl
      rw [tr ys.length xs e,tr ys.length ys rfl] at same
      have a := congrArg List.ofFn (h.inj _ hy same)
      simpa only [read_back] using a
    · exact False.elim (h.sep _ _ gt hx _ _ same.symm)
  · intro xs b hl
    obtain ⟨w,p,q⟩ := append_as_child xs b
    have one : (⟨xs,hl.le⟩ : Node d) = atDepth hl.le (TreeAudit.parent w) :=
      Subtype.ext p.symm
    have two : (⟨xs ++ [b],by simp;omega⟩ : Node d) =
        atDepth (show xs.length+1 ≤ d from hl) w := Subtype.ext q.symm
    dsimp only
    rw [one,two,at_eq,at_eq,strictly,marks_render,marks_render]
    exact h.step _ hl w

theorem embedding_equivalence (d n : ℕ) : Conditions d n ↔ TreeAudit.Embeds d n :=
  ⟨to_package,from_package⟩

theorem count_equivalence (d n : ℕ) : Enough d n ↔ 2^d ≤ TreeAudit.G n d := by
  have e : (range (n+1)).filter (fun i => d ≤ i) = Icc d n := by
    ext i
    simp [Nat.lt_succ_iff,and_comm]
  rw [Enough,e,TreeAudit.G]

theorem count_min (d : ℕ) : Least (Enough d) (TreeAudit.threshold d) := by
  refine ⟨(count_equivalence _ _).mpr (TreeAudit.threshold_spec _).2,?_⟩
  intro n hn
  have c := (count_equivalence d n).mp hn
  have le : d ≤ n := by
    by_contra! lt
    rw [TreeAudit.G,Icc_eq_empty_of_lt lt,sum_empty] at c
    exact not_le.mpr (by positivity : 0 < (2:ℕ)^d) c
  exact Nat.find_min' (show ∃ v, d ≤ v ∧ 2^d ≤ TreeAudit.G v d from
    ⟨_,TreeAudit.leaf_bound (TreeAudit.embeds_double d)⟩) ⟨le,c⟩

theorem dim_min (d : ℕ) : Least (Conditions d) (TreeAudit.dimension d) :=
  ⟨from_package (TreeAudit.dimension_spec d),
    fun _ h => TreeAudit.dimension_le (to_package h)⟩

theorem unique {p : ℕ → Prop} {m n : ℕ} (a : Least p m) (b : Least p n) : m = n :=
  Nat.le_antisymm (a.2 _ b.1) (b.2 _ a.1)

theorem conjecture_equivalence : Conjecture ↔ TreeAudit.OneExtra := by
  constructor
  · intro h d hd
    obtain ⟨k,n,hk,hn,up⟩ := h d hd
    rwa [unique hk (count_min d), unique hn (dim_min d)] at up
  · intro h d hd
    exact ⟨_,_,count_min d,dim_min d,h d hd⟩

#print axioms embedding_equivalence
#print axioms conjecture_equivalence
end MO168099

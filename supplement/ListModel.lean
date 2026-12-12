import TreeAudit.Tree
import Mathlib.Algebra.BigOperators.Fin

/-!
An independent rendering of the edited text of MathOverflow 168099.
All tree and cube vertices are lists. An actual edge appends a single
bit to a tree vertex. On the image side we compare the numbers of ones
and separately require preservation of every existing one.

Only TreeAudit.Tree is imported from the project. In particular this
comparison does not invoke the package's Original equivalence proof.
-/
namespace MO168099
open Finset

abbrev Node (d : ℕ) := {x : List Bool // x.length ≤ d}
abbrev Label (n : ℕ) := {x : List Bool // x.length = n}

def Conditions (d n : ℕ) : Prop :=
  ∃ f : Node d → Label n, Function.Injective f ∧
    ∀ (x : List Bool) (b : Bool) (h : x.length < d),
      let y := (f ⟨x,h.le⟩).val
      let z := (f ⟨x ++ [b],by simp; omega⟩).val
      y.count true < z.count true ∧
        ∀ i : ℕ, y[i]? = some true → z[i]? = some true

def Enough (d n : ℕ) : Prop :=
  2^d ≤ ∑ i ∈ (range (n+1)).filter (fun i => d ≤ i), Nat.choose n i

def Least (p : ℕ → Prop) (n : ℕ) : Prop := p n ∧ ∀ m, p m → n ≤ m

def Conjecture : Prop :=
  ∀ d : ℕ, 0 < d → ∃ k n : ℕ, Least (Enough d) k ∧ Least (Conditions d) n ∧ n ≤ k+1

variable {d n m : ℕ}

def marks (y : Label n) : Finset (Fin n) :=
  univ.filter fun i => y.val[i.val]? = some true

def render (s : Finset (Fin n)) : Label n :=
  ⟨List.ofFn (fun i => decide (i ∈ s)), List.length_ofFn⟩

theorem mark (y : Label n) (i : Fin n) :
    i ∈ marks y ↔ y.val[i.val]? = some true := by simp [marks]

theorem marks_render (s : Finset (Fin n)) : marks (render s) = s := by
  ext i
  simp [mark,render,List.getElem?_ofFn,i.isLt]

theorem marks_injective : Function.Injective (@marks n) := by
  intro y z eq
  apply Subtype.ext
  apply List.ext_getElem (y.property.trans z.property.symm)
  intro i hy hz
  let k : Fin n := ⟨i,hy.trans_eq y.property⟩
  have iff : y.val[i]? = some true ↔ z.val[i]? = some true := by
    exact (mark y k).symm.trans ((show k ∈ marks y ↔ k ∈ marks z by rw [eq]).trans (mark z k))
  rw [List.getElem?_eq_getElem hy,List.getElem?_eq_getElem hz] at iff
  simpa using iff

theorem count_fn (w : Fin n → Bool) :
    (List.ofFn w).count true = ∑ i, if w i = true then 1 else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih]
    simp [add_comm]

theorem count_marks (y : Label n) : y.val.count true = (marks y).card := by
  rcases y with ⟨ys,rfl⟩
  have h := count_fn ys.get
  rw [List.ofFn_get] at h
  rw [h,marks,card_filter]
  apply sum_congr rfl
  intro i _
  simp [List.getElem?_eq_getElem i.isLt]

theorem inclusion (y z : Label n) :
    (∀ i : ℕ, y.val[i]? = some true → z.val[i]? = some true) ↔ marks y ⊆ marks z := by
  constructor
  · intro keep k hk
    exact (mark z k).mpr (keep k.val ((mark y k).mp hk))
  · intro sub i hi
    have lt : i < n := (List.getElem?_eq_some_iff.mp hi).choose.trans_eq y.property
    exact (mark z ⟨i,lt⟩).mp (sub ((mark y ⟨i,lt⟩).mpr hi))

theorem strictly (y z : Label n) :
    (y.val.count true < z.val.count true ∧
      ∀ i : ℕ, y.val[i]? = some true → z.val[i]? = some true) ↔ marks y ⊂ marks z := by
  rw [count_marks,count_marks,inclusion]
  exact ⟨fun h => ⟨h.2,fun rev => (not_le.mpr h.1) (card_le_card rev)⟩,
    fun h => ⟨card_lt_card h,h.1⟩⟩

theorem render_injective : Function.Injective (@render n) := by
  intro x y e
  simpa only [marks_render] using congrArg marks e

theorem append_as_child (x : List Bool) (b : Bool) :
    ∃ w : TreeAudit.Word (x.length+1),
      List.ofFn (TreeAudit.parent w) = x ∧ List.ofFn w = x ++ [b] := by
  let w : TreeAudit.Word (x.length+1) := Fin.snoc x.get b
  have p : TreeAudit.parent w = x.get := by
    funext i
    simp [w,TreeAudit.parent]
  refine ⟨w,p ▸ ?_,?_⟩
  · exact List.ofFn_get _
  · rw [List.ofFn_succ',List.concat_eq_append]
    change List.ofFn (TreeAudit.parent w) ++ [w (Fin.last _)] = _
    rw [p,List.ofFn_get]
    simp [w]

def readAt (n : ℕ) (v : List Bool) (h : v.length=n) : TreeAudit.Word n :=
  fun i => v[i.val]'(i.isLt.trans_eq h.symm)

theorem read_back (v : List Bool) (h : v.length=n) :
    List.ofFn (readAt n v h) = v := by
  subst n
  exact List.ofFn_getElem v

theorem decode (w : TreeAudit.Word n) :
    readAt n (List.ofFn w) List.length_ofFn = w := by
  exact List.ofFn_injective (read_back (List.ofFn w) List.length_ofFn)

end MO168099

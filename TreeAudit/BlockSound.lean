import TreeAudit.BlockCheck
import TreeAudit.Tables
import Mathlib.Tactic.IntervalCases

/-!
Soundness of the chunk validator. Lookups may contain arbitrary data. The
inverse tests imply injectivity on the used vertices; the tagged inverse
on extensions bounds the fibers by the cardinality of Bool.
-/
namespace TreeAudit.BlockCheck

open Finset Packed Tables

variable {d n : ℕ} {r : Raw}

def lab (n : ℕ) (r : Raw) : Labels n :=
  fun i x => label n (r.entry (index i x))

def raised (n d : ℕ) (r : Raw) (x : Word d) : Cube n :=
  label n (r.ext (index d x))

def Good (n d : ℕ) (r : Raw) : Prop :=
  ∀ i : ℕ, i < 2^(d+1) → testAt n d r i = true

theorem chunks_suffice {k : ℕ} (size : 2^(d+1) ≤ k * 1024)
    (all : ∀ j : ℕ, j < k → chunk n d r j = true) :
    Good n d r := by
  intro i hi
  have hj : i / 1024 < k := by omega
  have h := (List.all_eq_true.mp (all _ hj)) (i % 1024)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change testAt n d r (1024 * (i / 1024) + i % 1024) = true at h
  rwa [Nat.div_add_mod] at h

theorem singleton_edge (p b : ℕ) (hb : b < n) :
    label n (p ||| (1 <<< b)) = insert (⟨b,hb⟩ : Fin n) (label n p) := by
  ext i
  simp only [label,mem_insert,mem_filter,mem_univ,true_and,Nat.one_shiftLeft,
    Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_iff]
  rw [Fin.ext_iff, or_comm,eq_comm (a:=b)]

namespace Good
variable (H : Good n d r)
include H

theorem ordinary {i : ℕ} (hi : i ≤ d) (x : Word i) :
    r.entry (index i x) < 2^n ∧ r.inv (r.entry (index i x)) = index i x := by
  obtain ⟨lo,up⟩ := between i x
  have h := H (index i x) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have nz : index i x ≠ 0 := ne_of_gt ((Nat.pow_pos (by decide : 0 < 2)).trans_le lo)
  simp only [testAt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff,beq_iff_eq] at h
  exact ⟨h.1.1.1,h.1.1.2.resolve_left nz⟩

theorem root (x : Word 0) : lab n r 0 x = ∅ := by
  have h := H 1 (by
    have lt : 0 < 2^d := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega)
  simp [testAt] at h
  have e : r.entry 1 = 0 := by aesop
  ext i
  simp [lab,index,e,label]

theorem insert_step (i : ℕ) (hi : i < d) (x : Word (i+1)) :
    ∃ b, lab n r (i+1) x = insert b (lab n r i (parent x)) := by
  obtain ⟨lo,up⟩ := between (i+1) x
  have h := H (index (i+1) x) (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have hh : ¬index (i+1) x < 2 := by
    rw [pow_succ] at lo
    have p : 0 < 2^i := Nat.pow_pos (by decide)
    omega
  simp only [testAt,if_neg hh,Bool.and_eq_true,decide_eq_true_iff,beq_iff_eq] at h
  obtain ⟨hb,he⟩ := h.1.2
  have e : index (i+1) x / 2 = index i (parent x) := by
    rw [index]
    cases x (Fin.last i) <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  refine ⟨⟨_,hb⟩,?_⟩
  rw [e] at he
  unfold lab
  rw [←he, singleton_edge _ _ hb]

theorem recover {i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) (x : Word i) (y : Word j)
    (he : lab n r i x = lab n r j y) : index i x = index j y := by
  obtain ⟨p,ex⟩ := H.ordinary hi x
  obtain ⟨q,ey⟩ := H.ordinary hj y
  exact ex.symm.trans ((congrArg r.inv (decode p q he)).trans ey)

theorem valid : IsLabelling d (lab n r) := by
  have sep (i j : ℕ) (h : i < j) (hj : j ≤ d) (x : Word i) (y : Word j) :
      lab n r i x ≠ lab n r j y := by
    intro he
    have e := H.recover (h.le.trans hj) hj x y he
    have less := (between i x).2.trans_le (Nat.pow_le_pow_right (by decide) h)
    rw [e] at less
    exact Nat.not_lt_of_le (between j y).1 less
  refine ⟨?_,?_,sep⟩
  · intro i hi x
    obtain ⟨b,he⟩ := H.insert_step i hi x
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,sep i _ (Nat.lt_succ_self i) hi _ _⟩
    exact he.symm ▸ subset_insert _ _
  · intro i hi x y he
    exact index_inj _ (H.recover hi hi _ _ he)

theorem unit (i : ℕ) (hi : i ≤ d) (x : Word i) : (lab n r i x).card = i := by
  refine Nat.le_antisymm ?_ (weight H.valid i hi x)
  induction i with
  | zero => rw [H.root,card_empty]
  | succ i ih =>
    obtain ⟨b,he⟩ := H.insert_step i hi x
    rw [he]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (ih (by omega) _))

theorem ext_info (x : Word d) :
    let z := index d x
    r.ext z < 2^n ∧ r.entry z &&& r.ext z = r.entry z ∧
      r.entry z ≠ r.ext z ∧ r.back (2*r.ext z + (r.tag z).toNat) = z := by
  obtain ⟨lo,up⟩ := between d x
  have h := H _ up
  simp only [testAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne] at h
  dsimp only
  obtain ⟨⟨⟨hh,hi⟩,hn⟩,ee⟩ := h.2.resolve_left (Nat.not_lt_of_le lo)
  exact ⟨hh,hi,hn,ee⟩

theorem strict (x : Word d) : lab n r d x ⊂ raised n d r x := by
  obtain ⟨hh,hi,hn,_⟩ := H.ext_info x
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨included n hi,fun he => hn (decode (H.ordinary le_rfl x).1 hh he)⟩

def table : Table d n where
  lab := lab n r
  valid := H.valid
  unit := H.unit
  raiseLeaf := raised n d r
  strict := H.strict

theorem cap : H.table.Cap 2 := by
  intro z
  let fiber := univ.filter fun x => raised n d r x = z
  let f : Word d → Bool := fun x => r.tag (index d x)
  have inj : Set.InjOn f ↑fiber := by
    intro x hx y hy eq
    have same : raised n d r x = raised n d r y :=
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    obtain ⟨loX,_,_,ex⟩ := H.ext_info x
    obtain ⟨loY,_,_,ey⟩ := H.ext_info y
    have he : r.ext (index d x) = r.ext (index d y) := decode loX loY same
    change r.tag (index d x) = r.tag (index d y) at eq
    rw [he,eq,ey] at ex
    exact index_inj _ ex.symm
  have le : fiber.card ≤ (univ : Finset Bool).card :=
    card_le_card_of_injOn f (fun _ _ => mem_univ _) inj
  rw [card_univ,Fintype.card_bool] at le
  exact le

end Good
end TreeAudit.BlockCheck

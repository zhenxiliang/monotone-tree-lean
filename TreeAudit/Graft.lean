import TreeAudit.Tables

/-! Attaching one labelled suffix tree to every leaf of a unit-step prefix. -/
namespace TreeAudit.Graft

open Finset Join Tables

variable {a b n m p q i j : ℕ}

/-- Concatenate two binary words without changing their order. -/
def cat (u : Word a) (v : Word b) : Word (a+b) := Fin.addCases u v

theorem first_cat (u : Word a) (v : Word b) : first a b (cat u v) = u := by
  funext x
  simp [first,cat]

theorem last_cat (u : Word a) (v : Word b) : last a b (cat u v) = v := by
  funext x
  simp [last,cat]

theorem cat_inj {u u' : Word a} {v v' : Word b} (h : cat u v = cat u' v') :
    u = u' ∧ v = v' := by
  constructor
  · simpa only [first_cat] using congrArg (first a b) h
  · simpa only [last_cat] using congrArg (last a b) h

theorem cat_parent (u : Word a) (v : Word (b+1)) :
    parent (i := a+b) (cat (a:=a) (b:=b+1) u v) = cat u (parent v) := by
  apply words_ext (a:=a) (b:=b)
  · rw [first_cat]
    exact first_cat u v
  · rw [last_cat]
    exact congrArg (@parent b) (last_cat u v)

/-- A coherent collection of suffixes with no collisions, including
collisions between suffixes attached to different leaves. -/
structure Forest (base : UnitTree a n) (h : ℕ) where
  tail : Word a → Labels n
  root : ∀ x y, tail x 0 y = base.lab a x
  step : ∀ i, i < h → ∀ x y, tail x i (parent y) ⊂ tail x (i+1) y
  inj : ∀ i, i ≤ h → ∀ x x' y y', tail x i y = tail x' i y' → x=x' ∧ y=y'
  sep : ∀ i j, i<j → j≤h → ∀ x x' y y', tail x i y ≠ tail x' j y'

namespace Forest
variable {A : UnitTree a n} {h : ℕ}

def combined (F : Forest A h) : Labels n :=
  fun i x => if hi : a ≤ i then
    F.tail (fun k => x ⟨k.val, lt_of_lt_of_le k.isLt hi⟩) (i-a) (tailWord a x)
    else A.lab i x

theorem after (F : Forest A h) (k : ℕ) (x : Word (a+k)) :
    F.combined (a+k) x = F.tail (first a k x) k (last a k x) := by
  unfold combined
  rw [dif_pos (Nat.le_add_right _ _)]
  have eqWord (f : Labels n) {d e : ℕ} (w : Word d) (z : Word e)
      (he : d = e) (hh : ∀ r s, r.val = s.val → w r = z s) : f d w = f e z := by
    subst e
    exact congrArg (f d) (funext fun r => hh r r rfl)
  apply eqWord _ _ _ (Nat.add_sub_cancel_left a k)
  intro r s e
  exact congrArg x (Fin.ext (congrArg (a+·) e))

theorem before (F : Forest A h) (hi : i ≤ a) (x : Word i) :
    F.combined i x = A.lab i x := by
  rcases Nat.eq_or_lt_of_le hi with he|hlt
  · subst i
    have he := F.after 0 x
    rw [F.root] at he
    exact he
  · exact dif_neg (Nat.not_le_of_lt hlt)

theorem weight (F : Forest A h) (i : ℕ) (hi : i ≤ h) (x : Word a) (y : Word i) :
    a + i ≤ (F.tail x i y).card := by
  induction i with
  | zero => simp only [F.root, A.unit _ le_rfl, Nat.add_zero, le_refl]
  | succ r ih =>
    exact Nat.succ_le_of_lt ((ih (by omega) (parent y)).trans_lt
      (card_lt_card (F.step r hi x y)))

theorem valid (F : Forest A h) : IsLabelling (a+h) F.combined := by
  constructor
  · intro i hi x
    by_cases hia : i < a
    · rw [F.before hia.le,F.before hia]
      exact A.valid.step _ hia x
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hia)
      change F.combined (a+k) (parent x) ⊂ F.combined (a+(k+1)) x
      rw [F.after k,F.after (k+1)]
      exact F.step k (by omega) _ (last a (k+1) x)
  · intro i hi x y eq
    by_cases hia : i ≤ a
    · rw [F.before hia,F.before hia] at eq
      exact A.valid.inj _ hia eq
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
      rw [F.after k,F.after k] at eq
      obtain ⟨hl,hr⟩ := F.inj k (by omega) _ _ _ _ eq
      exact words_ext hl hr
  · intro i j hij hj x y eq
    by_cases hja : j ≤ a
    · rw [F.before hja,F.before (hij.le.trans hja)] at eq
      exact A.valid.sep i j hij hja _ _ eq
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ j by omega)
    rw [F.after l] at eq
    by_cases hia : i ≤ a
    · rw [F.before hia] at eq
      have hw := F.weight l (by omega) (first a l y) (last a l y)
      rw [← eq,A.unit _ hia] at hw
      exact Nat.not_le_of_lt hij hw
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
    rw [F.after k] at eq
    exact F.sep k l (by omega) (by omega) _ _ _ _ eq

theorem embeds (F : Forest A h) : Embeds (a+h) n := ⟨F.combined,F.valid⟩

end Forest
end TreeAudit.Graft

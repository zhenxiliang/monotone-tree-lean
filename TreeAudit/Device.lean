import TreeAudit.Graft

/-!
D5. A device is a unit tree equipped with monotone flags at its leaves.
The first p flags replace pairs; q further flags replace ordinary bits.
-/
namespace TreeAudit.Device

open Finset Join Tables Graft

variable {a b n m p q p' q' : ℕ}

def blank (r : ℕ) : Word r := fun _ => false

def Gains (x y : Word p) := ∀ t, x t = true → y t = true

/-- The output tells us which flags are set. At an unset pair it also tells
us the original choice. Given all original choices, the leaf can be recovered. -/
structure Encoder (a n p q : ℕ) extends UnitTree a n where
  tag : Word a → Word p
  emit : Word a → Word p → Word q → Cube n
  zero : ∀ x, emit x (blank p) (blank q) = lab a x
  mono : ∀ x u u' v v', Gains u u' → Gains v v' → emit x u v ⊆ emit x u' v'
  flags : ∀ {x y u u' v v'}, emit x u v = emit y u' v' → u=u' ∧ v=v'
  exposed : ∀ {x y u u' v v'}, emit x u v = emit y u' v' →
    ∀ i, u i = false → tag x i = tag y i
  recover : ∀ {x y u u' v v'}, emit x u v = emit y u' v' → tag x = tag y → x = y

/-- A one-to-one extension simulates one independent bit. -/
def single (T : Table a n) (hc : T.Cap 1) : Encoder a n 0 1 where
  toUnitTree := T.toUnitTree
  tag := fun _ => blank 0
  emit := fun x _ v => T.bit x (v 0)
  zero := fun _ => rfl
  mono := fun x _ _ _ _ _ hv => T.bit_mono x (hv 0)
  flags := by
    intro x y u u' v v' he
    refine ⟨Subsingleton.elim _ _, ?_⟩
    funext i
    rw [Fin.eq_zero i]
    exact T.bit_flag he
  exposed := by
    intro x y u u' v v' he i
    exact Fin.elim0 i
  recover := fun he _ => T.bit_inj hc he

/-- An indexed two-to-one extension simulates one pair already activated. -/
def paired (T : Table a n) (I : Index T) : Encoder a n 1 0 where
  toUnitTree := T.toUnitTree
  tag := fun x _ => I.tag x
  emit := fun x u _ => T.bit x (u 0)
  zero := fun _ => rfl
  mono := fun x _ _ _ _ hu _ => T.bit_mono x (hu 0)
  flags := by
    intro x y u u' v v' he
    refine ⟨?_, Subsingleton.elim _ _⟩
    funext i
    rw [Fin.eq_zero i]
    exact T.bit_flag he
  exposed := by
    intro x y u u' v v' he i hi
    rw [Fin.eq_zero i] at hi
    have hu' : u' 0 = false := (T.bit_flag he).symm.trans hi
    change T.bit x (u 0) = T.bit y (u' 0) at he
    rw [hi,hu'] at he
    exact congrArg I.tag (T.valid.inj _ le_rfl he)
  recover := fun he h => I.bit_inj he (congrFun h 0)

def parallel (P : Encoder a n p q) (Q : Encoder b m p' q') :
    Encoder (a+b) (n+m) (p+p') (q+q') where
  toUnitTree := P.toUnitTree.concat Q.toUnitTree
  tag := fun x => cat (P.tag (first a b x)) (Q.tag (last a b x))
  emit := fun x u v => blocks
    (P.emit (first a b x) (first p p' u) (first q q' v))
    (Q.emit (last a b x) (last p p' u) (last q q' v))
  zero := by
    intro x
    rw [P.toUnitTree.final Q.toUnitTree x]
    exact congrArg₂ blocks (P.zero _) (Q.zero _)
  mono := by
    intro x u u' v v' hu hv
    exact blocks_mono
      (P.mono _ _ _ _ _ (fun i => hu (i.castAdd _)) (fun i => hv (i.castAdd _)))
      (Q.mono _ _ _ _ _ (fun i => hu (i.natAdd _)) (fun i => hv (i.natAdd _)))
  flags := by
    intro x y u u' v v' e
    obtain ⟨l,r⟩ := blocks_eq.mp e
    exact ⟨words_ext (P.flags l).1 (Q.flags r).1, words_ext (P.flags l).2 (Q.flags r).2⟩
  exposed := by
    intro x y u u' v v' e i
    obtain ⟨l,r⟩ := blocks_eq.mp e
    refine Fin.addCases (motive := fun j => u j = false →
      cat (P.tag (first a b x)) (Q.tag (last a b x)) j =
      cat (P.tag (first a b y)) (Q.tag (last a b y)) j) ?_ ?_ i
    · intro j hj
      simpa only [cat,Fin.addCases_left] using P.exposed l j hj
    · intro j hj
      simpa only [cat,Fin.addCases_right] using Q.exposed r j hj
  recover := by
    intro x y u u' v v' e ht
    obtain ⟨l,r⟩ := blocks_eq.mp e
    exact words_ext (P.recover l (cat_inj ht).1) (Q.recover r (cat_inj ht).2)

/-- Two two-to-one tables together can supply an injective extension.
The choice of which block to raise is the equality bit of the two indices. -/
def shared (T : Table a n) (S : Table b m) (I : Index T) (J : Index S) :
    Table (a+b) (n+m) where
  toUnitTree := T.toUnitTree.concat S.toUnitTree
  raiseLeaf := fun z =>
    let x := first a b z
    let y := last a b z
    if I.tag x = J.tag y then blocks (T.raiseLeaf x) (S.lab b y)
    else blocks (T.lab a x) (S.raiseLeaf y)
  strict := by
    intro z
    rw [T.toUnitTree.final S.toUnitTree z]
    dsimp only
    split
    · exact left_strict _ (T.strict _)
    · exact right_strict _ (S.strict _)

private theorem other_bool {x y z : Bool} (h : z ≠ x) (h' : z ≠ y) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

private theorem ext_ne_root (T : Table a n) (x y : Word a) : T.raiseLeaf x ≠ T.lab a y := by
  intro e
  have h := card_lt_card (T.strict x)
  rw [e,T.unit _ le_rfl,T.unit _ le_rfl] at h
  exact Nat.lt_irrefl _ h

theorem shared_cap (T : Table a n) (S : Table b m) (I : Index T) (J : Index S) :
    (shared T S I J).Cap 1 := by
  apply Table.cap_one
  intro x y h
  simp only [shared] at h
  split at h <;> split at h
  · rename_i hl hr
    obtain ⟨left,right⟩ := blocks_eq.mp h
    have e := S.valid.inj b le_rfl right
    exact words_ext (I.unique left (hl.trans ((congrArg J.tag e).trans hr.symm))) e
  · exact False.elim (ext_ne_root T _ _ (blocks_eq.mp h).1)
  · exact False.elim (ext_ne_root T _ _ (blocks_eq.mp h).1.symm)
  · rename_i hl hr
    obtain ⟨left,right⟩ := blocks_eq.mp h
    have e := T.valid.inj a le_rfl left
    rw [e] at hl
    exact words_ext e (J.unique right (other_bool hl hr))

end TreeAudit.Device

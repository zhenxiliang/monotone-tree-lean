import TreeAudit.Packed
import TreeAudit.Substitution

/-!
D6. A strengthening of the small packed checker: its actual labels are valid.
This lets us check the prescribed depth-two layout, which would be lost by
using the purely existential conclusion of Packed.accepted.
-/
namespace TreeAudit.PairedPacked

open TreeAudit.Packed TreeAudit.Substitution Finset

theorem labelled {d n table inverse : ℕ} (h : valid d n table inverse = true) :
    IsLabelling d (fun i x => label n (get n table (index i x))) := by
  let f : Labels n := fun i x => label n (get n table (index i x))
  have each (i : ℕ) (hi : i ≤ d) (x : Word i) :
      get (d+1) inverse (get n table (index i x)) = index i x ∧
      (index i x < 2 ∨ get n table (index i x / 2) &&& get n table (index i x) =
        get n table (index i x / 2)) := by
    obtain ⟨h1,h2⟩ := between i x
    have hi0 : index i x ≠ 0 := ne_of_gt ((Nat.pow_pos (by decide : 0<2)).trans_le h1)
    have hr : index i x < 2^(d+1) :=
      h2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have ok := List.all_eq_true.mp h _ (List.mem_range.mpr hr)
    simpa [testAt,hi0] using ok
  have recover (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) (x : Word i) (y : Word j)
      (same : f i x = f j y) : index i x = index j y := by
    have bound (k : ℕ) : get n table k < 2^n := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have eq := decode (bound (index i x)) (bound (index j y)) same
    exact (each i hi x).1.symm.trans ((congrArg (get (d+1) inverse) eq).trans (each j hj y).1)
  have sep (i j : ℕ) (hij : i < j) (hj : j ≤ d) (x : Word i) (y : Word j) :
      f i x ≠ f j y := by
    intro same
    have eq := recover i j (by omega) hj x y same
    have less := (between i x).2.trans_le (Nat.pow_le_pow_right (by decide) hij)
    exact (not_le_of_gt less) (eq.symm ▸ (between j y).1)
  refine ⟨?_,?_,sep⟩
  · intro i hi x
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,sep _ _ (Nat.lt_succ_self _) hi _ _⟩
    have pair := (each (i+1) hi x).2
    have p : index (i+1) x / 2 = index i (parent x) := by
      rw [index]
      cases x (Fin.last i) <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
    have lb : 2 ≤ index (i+1) x :=
      le_trans (show 2 ≤ 2^(i+1) from by
        rw [pow_succ]
        have hq : 0 < 2^i := Nat.pow_pos (by decide)
        omega) (between (i+1) x).1
    rw [p] at pair
    exact included n (pair.resolve_left (not_lt.mpr lb))
  · intro i hi x y same
    exact index_inj i (recover _ _ hi hi _ _ same)

def coord (n : ℕ) (hn : 4 ≤ n) (x : Fin 2 × Bool) : Fin n :=
  ⟨2*x.1.val + x.2.toNat, by rcases x with ⟨i,b⟩; cases b <;> simp <;> omega⟩

theorem coord_inj (n : ℕ) (hn : 4 ≤ n) : Function.Injective (coord n hn) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have e := congrArg Fin.val h
  cases b <;> cases c <;> simp [coord] at e ⊢ <;> omega

def starts (n : ℕ) (hn : 4 ≤ n) (table : ℕ) : Prop :=
  ∀ u : Word 2, label n (get n table (index 2 u)) =
    univ.image (fun i => coord n hn (i,u i))

instance (n : ℕ) (hn : 4 ≤ n) (table : ℕ) : Decidable (starts n hn table) := by
  unfold starts
  infer_instance

theorem paired {h n table inverse : ℕ} (hn : 4 ≤ n)
    (hv : valid (2+h) n table inverse = true)
    (hs : starts n hn table) : HasPairs n 2 h :=
  ⟨_,coord n hn,labelled hv,coord_inj _ _,hs⟩

end TreeAudit.PairedPacked

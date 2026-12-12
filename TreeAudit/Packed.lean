import TreeAudit.Tree

/-! A reflective checker for small trees. The inputs are naturals representing
packed labels and an inverse table. The actual verification uses kernel
reduction, not a native-code declaration. Heap index zero is unused. -/
namespace TreeAudit.Packed
open Finset

def index : ∀ i : ℕ, Word i → ℕ
  | 0, _ => 1
  | i+1, x => 2 * index i (parent x) + (x (Fin.last i)).toNat

theorem between (i : ℕ) (x : Word i) :
    2^i ≤ index i x ∧ index i x < 2^(i+1) := by
  induction i with
  | zero => simp [index]
  | succ i ih =>
    obtain ⟨lo,hi⟩ := ih (parent x)
    rw [index, pow_succ, pow_succ]
    rw [pow_succ] at hi
    cases x (Fin.last i) <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem index_inj (i : ℕ) : Function.Injective (index i) := by
  induction i with
  | zero => exact fun x y _ => Subsingleton.elim x y
  | succ i ih =>
    intro x y h
    rw [index,index] at h
    have both : index i (parent x) = index i (parent y) ∧ x (Fin.last i) = y (Fin.last i) := by
      cases a : x (Fin.last i) <;> cases b : y (Fin.last i) <;>
        rw [a,b] at h <;> simp at h ⊢ <;> omega
    have same : Fin.init (α:=fun _ => Bool) x = Fin.init (α:=fun _ => Bool) y := ih both.1
    exact (Fin.snoc_init_self (α:=fun _ => Bool) x).symm.trans
      ((congrArg₂ (fun z a => Fin.snoc (α:=fun _ => Bool) z a) same both.2).trans
        (Fin.snoc_init_self (α:=fun _ => Bool) y))

def get (width table i : ℕ) : ℕ := (table >>> (width*i)) % 2^width
def label (n code : ℕ) : Cube n := univ.filter (fun i => code.testBit i.val)

theorem decode {n a b : ℕ} (ha : a < 2^n) (hb : b < 2^n)
    (same : label n a = label n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < n
  · have eq := congrArg (fun A : Cube n => (⟨i,h⟩ : Fin n) ∈ A) same
    simp only [label,mem_filter,mem_univ,true_and] at eq
    exact Bool.eq_iff_iff.mpr (Iff.of_eq eq)
  · have hpow := Nat.pow_le_pow_right (n:=2) (by decide) (le_of_not_gt h)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hpow), Nat.testBit_lt_two_pow (hb.trans_le hpow)]

theorem included {a b : ℕ} (n : ℕ) (h : a &&& b = a) :
    label n a ⊆ label n b := by
  intro i hi
  have e := congrArg (fun x : ℕ => x.testBit i.val) h
  simp only [label,mem_filter,mem_univ,true_and] at hi ⊢
  simpa [Nat.testBit_and,hi] using e

def testAt (d n table inverse i : ℕ) : Bool :=
  let v := get n table i
  let p := get n table (i/2)
  (i == 0 || get (d+1) inverse v == i) && (decide (i<2) || p &&& v == p)
def valid (d n table inverse : ℕ) : Bool :=
  (List.range (2^(d+1))).all (testAt d n table inverse)

theorem accepted {d n table inverse : ℕ} (h : valid d n table inverse = true) :
    Embeds d n := by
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
  refine ⟨f,⟨?_,?_,sep⟩⟩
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
end TreeAudit.Packed

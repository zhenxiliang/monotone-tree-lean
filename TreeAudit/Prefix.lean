import TreeAudit.Assemble
import TreeAudit.Forced
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi

open Finset
open scoped Classical
noncomputable section
namespace TreeAudit.Prefix

/-! The actual lower triangular binary code of A1. Only coefficients attached to
    early input bits are used; redundant entries of a table allow a literal
    product sampling space with uniform marginals. -/
variable {j n : ℕ}
abbrev Bit := ZMod 2
abbrev Bits (j : ℕ) := Fin j → Bit
abbrev Slot (q : Fin j → ℕ) (i : Fin j) := Fin (q i) → Bit
abbrev Blocks (q : Fin j → ℕ) (n : ℕ) := (Σ i, Slot q i) ↪ Fin n
abbrev Table (q : Fin j → ℕ) := ∀ i, Fin j → Slot q i

def bitEquiv : Bool ≃ Bit := Fintype.equivOfCardEq (by rw [Fintype.card_bool,ZMod.card])

variable {q : Fin j → ℕ}
theorem slot_card (q : Fin j → ℕ) (i : Fin j) : Fintype.card (Slot q i) = 2^(q i) := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem blocks_exist (h : ∑ i, 2^(q i) ≤ n) : Nonempty (Blocks q n) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_sigma,slot_card,Fintype.card_fin] using h

def code (e : Blocks q n) (i : Fin j) (v : Slot q i) := e ⟨i,v⟩

theorem code_inj (e : Blocks q n) (i : Fin j) : Function.Injective (code e i) :=
  fun _ _ eq => sigma_mk_injective (e.injective eq)

theorem code_disjoint (e : Blocks q n) (i k : Fin j) (a : Slot q i) (b : Slot q k)
    (h : code e i a = code e k b) : i=k :=
  (Sigma.mk.inj (e.injective h)).1

def early (q : Fin j → ℕ) (i : Fin j) : Finset (Fin j) :=
  univ.filter (fun k => k.val + q i ≤ i.val)

/-- The deterministic basis uses coordinates in reverse chronological order. -/
def recent (i : Fin j) (k : ℕ) : Fin j := ⟨i.val-k,by omega⟩

def row (q : Fin j → ℕ) (i : Fin j) (a : Fin j → Slot q i) : Bits j →+ Slot q i where
  toFun x := fun t =>
    x (recent i t.val) + ∑ k ∈ early q i, x k * a k t
  map_zero' := by ext; simp
  map_add' x y := by
    funext t
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
    ring

def maps (a : Table q) (i : Fin j) : Bits j →+ Slot q i := row q i (a i)

theorem row_restrict (q : Fin j → ℕ) (i : Fin j) (a : Fin j → Slot q i)
    {x y : Bits j} (h : ∀ k : Fin j, k.val ≤ i.val → x k = y k) :
    row q i a x = row q i a y := by
  funext t
  change x (recent i t.val) + ∑ k ∈ early q i, x k * a k t =
    y (recent i t.val) + ∑ k ∈ early q i, y k * a k t
  rw [h _ (Nat.sub_le _ _)]
  congr 1
  refine sum_congr rfl (fun k hk => ?_)
  rw [h _ (le_trans (Nat.le_add_right _ _) (mem_filter.mp hk).2)]

theorem row_separates (q : Fin j → ℕ) (i : Fin j) (a : Fin j → Slot q i)
    (hp : 0 < q i) {x y : Bits j}
    (h : ∀ k : Fin j, k.val < i.val → x k = y k) (hne : x i ≠ y i) :
    row q i a x ≠ row q i a y := by
  intro eq
  let z : Fin (q i) := ⟨0,hp⟩
  have hh := congrFun eq z
  change x i + ∑ k ∈ early q i, x k * a k z =
    y i + ∑ k ∈ early q i, y k * a k z at hh
  have heq : (∑ k ∈ early q i, x k * a k z) =
      ∑ k ∈ early q i, y k * a k z := by
    refine sum_congr rfl (fun k hk => ?_)
    have : k.val + q i ≤ i.val := (mem_filter.mp hk).2
    rw [h k (by omega)]
  rw [heq] at hh
  exact hne (add_right_cancel hh)

/-- Image of the whole set of input strings through a fixed matrix. -/
def node (e : Blocks q n) (a : Table q) : Bits j → Cube n :=
  Mixture.label (maps a) univ (code e)

def family (e : Blocks q n) (a : Table q) : Assemble.Family n :=
  univ.image (node e a)

def pad (j : ℕ) {t : ℕ} (x : Word t) : Bits j :=
  fun i => if hi : i.val < t then bitEquiv (x ⟨i.val,hi⟩) else 0

def partialSlots (j t : ℕ) : Finset (Fin j) := univ.filter fun i => i.val < t

def tree (e : Blocks q n) (a : Table q) : Labels n :=
  fun t x => Mixture.label (maps a) (partialSlots j t) (code e) (pad j x)

theorem partial_card {t : ℕ} (h : t ≤ j) : (partialSlots j t).card = t := by
  have he : partialSlots j t = univ.image (Fin.castLE h) := by
    ext i
    simp only [partialSlots,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    · rintro ⟨i,rfl⟩; exact i.isLt
  rw [he,card_image_of_injective _ (Fin.castLE_injective h),card_univ,Fintype.card_fin]

theorem tree_card (e : Blocks q n) (a : Table q) (t : ℕ) (ht : t ≤ j) (x : Word t) :
    (tree e a t x).card = t := by
  unfold tree Mixture.label
  rw [card_image_of_injective _ (fun i k he => code_disjoint e i k _ _ he),partial_card ht]

theorem tree_step (e : Blocks q n) (a : Table q) (t : ℕ) (ht : t < j) (x : Word (t+1)) :
    tree e a t (parent x) ⊂ tree e a (t+1) x := by
  apply ssubset_iff_subset_ne.mpr
  constructor
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have hv : i.val < t := (mem_filter.mp hi).2
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,?_⟩
    apply congrArg (code e i)
    apply row_restrict
    intro k hk
    simp only [pad,dif_pos (show k.val<t by omega),dif_pos (show k.val<t+1 by omega)]
    rfl
  · intro eq
    have h := congrArg Finset.card eq
    rw [tree_card e a _ ht.le,tree_card e a _ ht] at h
    omega

theorem tree_injective (e : Blocks q n) (a : Table q) (hq : ∀ i, 0 < q i)
    (t : ℕ) (ht : t ≤ j) : Function.Injective (tree e a t) := by
  intro x y he
  by_contra hne
  let R := univ.filter (fun k : Fin t => x k ≠ y k)
  have hr : R.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨r,hr,hmin⟩ := exists_min_image R Fin.val hr
  let i := r.castLE ht
  have ne : maps a i (pad j x) ≠ maps a i (pad j y) := by
    apply row_separates _ _ _ (hq i)
    · intro k hk
      have hki : k.val < r.val := hk
      let m : Fin t := ⟨k.val,by omega⟩
      have hm : x m = y m := by
        by_contra e
        have hx := hmin m (mem_filter.mpr ⟨mem_univ _,e⟩)
        exact (not_le.mpr hki) hx
      simp only [pad,dif_pos (show k.val<t by omega)]
      exact congrArg bitEquiv hm
    · have hm : x r ≠ y r := (mem_filter.mp hr).2
      simp only [pad,dif_pos (show i.val<t from r.isLt)]
      exact fun eq => hm (bitEquiv.injective eq)
  have hm : code e i (maps a i (pad j x)) ∈ tree e a t x :=
    mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,r.isLt⟩,rfl⟩
  rw [he] at hm
  obtain ⟨k,hk,hz⟩ := mem_image.mp hm
  have hi : k = i := code_disjoint e k i _ _ hz
  subst k
  exact ne (code_inj e i hz.symm)

theorem tree_full (e : Blocks q n) (a : Table q) (x : Word j) :
    tree e a j x = node e a (pad j x) := by
  have he : partialSlots j j = univ := by
    ext i; simp [partialSlots,i.isLt]
  rw [tree,he,node]

theorem pad_surj (j : ℕ) : Function.Surjective (fun x : Word j => pad j x) := by
  intro u
  refine ⟨fun i => bitEquiv.symm (u i), ?_⟩
  funext i
  simp [pad,i.isLt]

theorem node_injective (e : Blocks q n) (a : Table q) (hq : ∀ i, 0 < q i) :
    Function.Injective (node e a) := by
  intro x y h
  obtain ⟨u,rfl⟩ := pad_surj j x
  obtain ⟨v,rfl⟩ := pad_surj j y
  change node e a (pad j u) = node e a (pad j v) at h
  rw [← tree_full,← tree_full] at h
  rw [tree_injective e a hq _ le_rfl h]

theorem node_card (e : Blocks q n) (a : Table q) (u : Bits j) :
    (node e a u).card = j := by
  obtain ⟨x,rfl⟩ := pad_surj j u
  exact (congrArg Finset.card (tree_full e a x)).symm.trans (tree_card e a _ le_rfl _)

theorem realized (e : Blocks q n) (a : Table q) (hq : ∀ i, 0 < q i) :
    Assemble.Realized n j (family e a) := by
  refine ⟨tree e a,⟨tree_step e a,tree_injective e a hq,?_⟩,tree_card e a,?_⟩
  · intro i k hik hk x y h
    have hc := congrArg Finset.card h
    rw [tree_card e a _ (hik.trans_le hk).le,tree_card e a _ hk] at hc
    omega
  · ext z
    constructor
    · intro hz
      obtain ⟨u,_,rfl⟩ := mem_image.mp hz
      obtain ⟨x,rfl⟩ := pad_surj j u
      exact mem_image.mpr ⟨x,mem_univ _,tree_full e a x⟩
    · intro hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨pad j x,mem_univ _,(tree_full e a x).symm⟩

/-- Translation of the inputs induces a permutation of the physical slots,
    fixing any slots left unused outside all the blocks. -/
def shift (e : Blocks q n) (a : Table q) (u : Bits j) : Equiv.Perm (Fin n) :=
  Equiv.Perm.viaFintypeEmbedding (Equiv.sigmaCongrRight (fun i => Equiv.addRight (maps a i u))) e

theorem shift_node (e : Blocks q n) (a : Table q) (u v : Bits j) :
    (node e a v).image (shift e a u) = node e a (v+u) := by
  unfold node Mixture.label
  rw [image_image]
  apply image_congr
  intro i _
  rw [Function.comp_apply,code,shift,Equiv.Perm.viaFintypeEmbedding_apply_image]
  simp only [Equiv.sigmaCongrRight_apply,map_add]
  rfl

theorem sum_shift (e : Blocks q n) (a : Table q) (u : Bits j) (h : ℕ)
    (f : Cube n → ℝ)
    (hf : ∀ T, f (T.image (shift e a u)) = f T) :
    ∑ T ∈ Swap.supersets h (node e a u), f T =
      ∑ T ∈ Swap.supersets h (node e a 0), f T := by
  let p := shift e a u
  have he : (node e a 0).image p = node e a u := by rw [show p=shift e a u from rfl,shift_node,zero_add]
  have inverse (p : Equiv.Perm (Fin n)) (T : Cube n) : (T.image p).image p.symm = T := by
    rw [image_image]
    have hi : (⇑p.symm ∘ ⇑p) = id := by ext; simp
    rw [hi,image_id]
  have transport {A B : Cube n} (r : Equiv.Perm (Fin n)) (hr : A.image r = B)
      {T : Cube n} (ht : T ∈ Swap.supersets h A) :
      T.image r ∈ Swap.supersets h B := by
    obtain ⟨has,hcard⟩ := Swap.mem_sup.mp ht
    rw [← hr]
    exact Swap.mem_sup.mpr ⟨image_subset_image has,
      by rw [card_image_of_injective _ r.injective,hcard]⟩
  symm
  refine sum_nbij' (fun T => T.image p) (fun T => T.image p.symm)
    (fun _ ht => transport p he ht) (fun _ ht => transport p.symm ?_ ht)
    (fun T _ => inverse p T) (fun T _ => inverse p.symm T) (fun T _ => (hf T).symm)
  rw [← he,inverse]

theorem smooth_shift (e : Blocks q n) (a : Table q) (hq : ∀ i, 0 < q i) (u : Bits j)
    (ell : ℕ) (δ M : ℝ) (T : Cube n) :
    Swap.smoothed (family e a) ell δ M (T.image (shift e a u)) =
      Swap.smoothed (family e a) ell δ M T := by
  unfold Swap.smoothed family
  rw [sum_image (node_injective e a hq).injOn,sum_image (node_injective e a hq).injOn]
  congr 2
  symm
  refine sum_nbij' (fun v => v+u) (fun v => v-u)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _) ?_
  intro v _
  dsimp only
  rw [← shift_node e a u v,← image_sdiff _ _ (shift e a u).injective,
    card_image_of_injective _ (shift e a u).injective]

theorem uniform_cond (e : Blocks q n) (a : Table q) (hq : ∀ i, 0 < q i)
    (u : Bits j) {h : ℕ} (hj : j ≤ h) (ell : ℕ) (δ M : ℝ) :
    Swap.cond h (node e a u) (Swap.smoothed (family e a) ell δ M) =
    Swap.cond h (node e a 0) (Swap.smoothed (family e a) ell δ M) := by
  have size (v : Bits j) : (node e a v).card ≤ h := by rw [node_card]; exact hj
  unfold Swap.cond
  rw [Forced.supersets_card (size u),Forced.supersets_card (size 0),
    node_card,node_card]
  congr 1
  exact sum_shift e a u h _ (fun T => congrArg Inv.inv (smooth_shift e a hq u ell δ M T))

end TreeAudit.Prefix

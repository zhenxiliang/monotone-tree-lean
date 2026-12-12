import Mathlib.Logic.Equiv.Fintype
import TreeAudit.Half
import TreeAudit.Swap

/-! A4: A finite-only proof of the mixture identity.
For each fixed set A of unavailable auxiliary slots, c_k is a nonnegative
combination of indicators of simultaneous kernels. No integral is needed.
The shift b in mixture is the number of nonzero positions already charged.
-/
open Finset
open scoped Classical
noncomputable section
namespace TreeAudit.Mixture
open TreeAudit.Swap

/-- Difference recurrence, including the endpoint k=0. -/
theorem difference (L k : ℕ) :
    coeff L k - coeff L (k+1) = (L:ℝ) / ((L+1:ℕ):ℝ) * coeff (L+1) k := by
  have hc : ((L+k+1).choose (k+1):ℝ)*((k+1:ℕ):ℝ) =
       ((L+k+1).choose k:ℝ)*((L+1:ℕ):ℝ) := by
    exact_mod_cast (show (L+k+1).choose (k+1)*(k+1) = (L+k+1).choose k*(L+1)
      by rw [Nat.choose_succ_right_eq, show L+k+1-k=L+1 by omega])
  have eq : coeff L (k+1) * ((L+1:ℕ):ℝ) = coeff (L+1) k * ((k+1:ℕ):ℝ) := by
    have h0 : 0 < ((L+k+1).choose (k+1):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h1 : 0 < ((L+k+1).choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    unfold coeff
    rw [show L+(k+1)=L+k+1 by omega,show L+1+k=L+k+1 by omega,
      inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff h0.ne' h1.ne']
    exact (mul_comm _ _).trans (hc.symm.trans (mul_comm _ _))
  have hk : 0 < ((k+1:ℕ):ℝ) := by positivity
  have hl : 0 < ((L+1:ℕ):ℝ) := by positivity
  apply mul_left_cancel₀ hk.ne'
  rw [coeff_step]
  rw [div_mul_eq_mul_div,← mul_div_assoc,eq_div_iff hl.ne', mul_assoc, eq]
  ring

variable {I G H : Type*} [AddGroup G] [AddGroup H]
    {V : I → Type*} [∀ i, AddGroup (V i)] (L : ∀ i, G →+ V i)

def kerFamily (S : Finset I) : AddSubgroup G :=
  ⨅ i ∈ S, (L i).ker

theorem mem_kerFamily {u : G} {S : Finset I} :
    u ∈ kerFamily L S ↔ ∀ i ∈ S, L i u = 0 := by
  simp only [kerFamily, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]

def misses (A : Finset I) (u : G) : ℕ :=
  (A.filter (fun i => L i u ≠ 0)).card

private theorem power_split {a : I} {A : Finset I} (ha : a ∉ A)
    (Y : Finset I → ℝ) :
    (∑ S ∈ (insert a A).powerset, Y S) =
      (∑ S ∈ A.powerset, Y S) + ∑ S ∈ A.powerset, Y (insert a S) := by
  have no (S : Finset I) (h : S ∈ A.powerset) : a ∉ S :=
    fun hv => ha (mem_powerset.mp h hv)
  have hd : Disjoint A.powerset (A.powerset.image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro S hS hi
    obtain ⟨T,_,rfl⟩ := mem_image.mp hi
    exact no _ hS (mem_insert_self _ _)
  rw [powerset_insert, sum_union hd, sum_image]
  intro S hS T hT eq
  have er := congrArg (fun B : Finset I => B.erase a) eq
  simpa only [erase_insert (no _ hS),erase_insert (no _ hT)] using er

/-- Simultaneous mixture for every input u; the weights depend on A and
    the coefficient parameters but not on u. -/
theorem mixture (A : Finset I) (ell b : ℕ) :
    ∃ w : Finset I → ℝ, (∀ S ∈ A.powerset, 0 ≤ w S) ∧
      ∀ u, coeff ell (misses L A u+b) =
        ∑ S ∈ A.powerset, if u ∈ kerFamily L S then w S else 0 := by
  induction A using Finset.induction_on generalizing ell b with
  | empty =>
    refine ⟨fun _ => coeff ell b, fun _ _ => (coeff_pos _ _).le, ?_⟩
    intro u
    simp [misses,mem_kerFamily]
  | @insert a A ha ih =>
    obtain ⟨w,hw,h⟩ := ih ell (b+1)
    obtain ⟨z,hz,h'⟩ := ih (ell+1) b
    let c : ℝ := (ell:ℝ)/((ell+1:ℕ):ℝ)
    have hc : 0 ≤ c := by unfold c; positivity
    let W (S : Finset I) := if a ∈ S then c*z (S.erase a) else w S
    refine ⟨W,?_,?_⟩
    · intro S hS
      rw [powerset_insert] at hS
      rcases mem_union.mp hS with hy|hy
      · have hn : a ∉ S := fun hm => ha (mem_powerset.mp hy hm)
        simpa [W,hn] using hw S hy
      · obtain ⟨T,hT,rfl⟩ := mem_image.mp hy
        have hn : a ∉ T := fun hm => ha (mem_powerset.mp hT hm)
        simpa [W,erase_insert hn] using mul_nonneg hc (hz T hT)
    · intro u
      rw [power_split ha]
      have val (S : Finset I) (hS : S ∈ A.powerset) : W S = w S :=
        if_neg (fun hm => ha (mem_powerset.mp hS hm))
      have val' (S : Finset I) (hS : S ∈ A.powerset) : W (insert a S) = c*z S := by
        have hn : a ∉ S := fun hm => ha (mem_powerset.mp hS hm)
        simp [W,erase_insert hn]
      have hh : (∑ S ∈ A.powerset, if u ∈ kerFamily L S then W S else 0) =
          coeff ell (misses L A u + (b+1)) := by
        rw [h]
        exact sum_congr rfl (fun S hS => by rw [val S hS])
      rw [hh]
      by_cases hzero : L a u = 0
      · have heq : misses L (insert a A) u = misses L A u := by
          simp [misses,filter_insert,hzero]
        have hh' : (∑ S ∈ A.powerset, if u ∈ kerFamily L (insert a S) then
              W (insert a S) else 0) = c * coeff (ell+1) (misses L A u + b) := by
          rw [h',mul_sum]
          refine sum_congr rfl (fun S hS => ?_)
          rw [val' S hS]
          simp [mem_kerFamily,hzero,mul_ite]
        rw [hh',heq,← Nat.add_assoc]
        have hd : coeff ell (misses L A u + b) - coeff ell (misses L A u + b + 1) =
            c * coeff (ell+1) (misses L A u + b) := difference _ _
        linarith only [hd]
      · have heq : misses L (insert a A) u = misses L A u + 1 := by
          have hn : a ∉ A.filter (fun i => L i u ≠ 0) := by simp [ha]
          simp [misses,filter_insert,hzero,card_insert_of_not_mem hn]
        rw [heq,show misses L A u+1+b=misses L A u+(b+1) by omega]
        simp [mem_kerFamily,hzero]

/-- A4 weighted half bound with the actual c_k for a fixed set A of
    unavailable auxiliary positions. -/
theorem half_fixed [Fintype G] (A : Finset I) (ell : ℕ)
    (p : G →+ H) (y : H) (hy : y ≠ 0) :
    (∑ u ∈ univ.filter (fun u => p u = y), coeff ell (misses L A u)) ≤
      (∑ u, coeff ell (misses L A u)) / 2 := by
  obtain ⟨w,hw,h⟩ := mixture L A ell 0
  exact Half.weighted_half A.powerset (kerFamily L) w
    (fun u => coeff ell (misses L A u)) hw (fun u => by simpa using h u) p y hy

variable {n : ℕ}

private def liftOutside (T S : Finset (Fin n)) (hd : ∀ a ∈ S, a ∉ T) :
    {z : {a // a ∉ T} // z.1 ∈ S} ≃ {a // a ∈ S} where
  toFun z := ⟨z.1.1,z.2⟩
  invFun z := ⟨⟨z.1,hd _ z.2⟩,z.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem outside_perm (T S R : Finset (Fin n)) (hs : ∀ a ∈ S, a ∉ T)
    (hr : ∀ a ∈ R, a ∉ T) (hcard : S.card = R.card) :
    ∃ e : Equiv.Perm (Fin n), (∀ a ∈ T, e a = a) ∧ S.image e = R := by
  let C := {a // a ∉ T}
  let f : {z:C // z.1 ∈ S} ≃ {z:C // z.1 ∈ R} :=
    ((liftOutside T S hs).trans (equivOfCardEq hcard)).trans (liftOutside T R hr).symm
  let g : Equiv.Perm C := Equiv.extendSubtype f
  let e : Equiv.Perm (Fin n) := g.extendDomain (p:=fun a => a ∉ T) (Equiv.refl C)
  refine ⟨e,fun a ha => ?_,?_⟩
  · exact g.extendDomain_apply_not_subtype (p:=fun a => a ∉ T)
      (Equiv.refl C) (by simpa using ha)
  · apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ e.injective,hcard])
    apply image_subset_iff.mpr
    intro a ha
    have h := Equiv.extendSubtype_mem f ⟨a,hs _ ha⟩ ha
    unfold e
    rw [g.extendDomain_apply_subtype (p:=fun z => z ∉ T) (Equiv.refl C) (b:=a) (hs _ ha)]
    exact h

/-- Uniform h-set averages only depend on the size of the required
    coordinates outside T, since permutations fixing T preserve the law. -/
theorem symmetric_sum (T S R : Finset (Fin n)) (h ell : ℕ)
    (hs : ∀ a ∈ S, a ∉ T) (hr : ∀ a ∈ R, a ∉ T) (hcard : S.card = R.card) :
    ∑ U ∈ supersets h T, coeff ell (S \ U).card =
    ∑ U ∈ supersets h T, coeff ell (R \ U).card := by
  obtain ⟨e,he,hr'⟩ := outside_perm T S R hs hr hcard
  have toSup (p : Equiv.Perm (Fin n)) (hp : ∀ a ∈ T, p a = a)
      (U) (hu : U ∈ supersets h T) : U.image p ∈ supersets h T := by
    obtain ⟨htu,hsize⟩ := mem_sup.mp hu
    exact mem_sup.mpr ⟨fun a ha => mem_image.mpr ⟨a,htu ha,hp a ha⟩,
      by rw [card_image_of_injective _ p.injective,hsize]⟩
  refine sum_nbij' (fun U => U.image e) (fun U => U.image e.symm)
    (toSup e he) (toSup e.symm (fun a ha => e.symm_apply_eq.mpr (he a ha).symm)) ?_ ?_ ?_
  · intro U _
    dsimp only; rw [image_image]
    have heq : (⇑e.symm ∘ ⇑e) = id := by ext; simp
    rw [heq,image_id]
  · intro U _
    dsimp only; rw [image_image]
    have heq : (⇑e ∘ ⇑e.symm) = id := by ext; simp
    rw [heq,image_id]
  · intro U _
    rw [← hr', ← image_sdiff _ _ e.injective,card_image_of_injective _ e.injective]

/-- A4: replace the actual outside coordinates of one path by the fixed
    auxiliary coordinates indexed by that path's nonzero groups. -/
theorem remap (T R : Finset (Fin n)) (h ell : ℕ)
    (I₀ : Finset I) (aux : I → Fin n) (u : G)
    (hin : Set.InjOn aux ↑I₀) (ha : ∀ i ∈ I₀, aux i ∉ T)
    (hr : ∀ y ∈ R, y ∉ T) (hc : R.card = misses L I₀ u) :
    ∑ U ∈ supersets h T, coeff ell (R \ U).card =
    ∑ U ∈ supersets h T, coeff ell (misses L (I₀.filter (fun i => aux i ∉ U)) u) := by
  let F := I₀.filter (fun i => L i u ≠ 0)
  let S := F.image aux
  have hs (y) (hy : y ∈ S) : y ∉ T := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ha i (mem_filter.mp hi).1
  have hcard : R.card = S.card := by
    have hin' : Set.InjOn aux ↑F := hin.mono (by exact_mod_cast filter_subset _ _)
    rw [hc,show S.card = F.card from card_image_of_injOn hin']
    rfl
  rw [symmetric_sum T R S h ell hr hs hcard]
  refine sum_congr rfl (fun U hU => ?_)
  let X := (I₀.filter (fun i => aux i ∉ U)).filter (fun i => L i u ≠ 0)
  have hXsub : X ⊆ I₀ := Subset.trans (filter_subset _ _) (filter_subset _ _)
  have hi : Set.InjOn aux ↑X := hin.mono (by exact_mod_cast hXsub)
  have heq : S \ U = X.image aux := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy,hz⟩ := mem_sdiff.mp hy
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hy
      obtain ⟨hf1,hf2⟩ := mem_filter.mp hi'
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hf1,hz⟩,hf2⟩,rfl⟩
    · intro hy
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hy
      obtain ⟨hf1,hf2⟩ := mem_filter.mp hi'
      obtain ⟨hf1,hz⟩ := mem_filter.mp hf1
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨hf1,hf2⟩,rfl⟩,hz⟩
  rw [heq,card_image_of_injOn hi]
  rfl

/-- Uniform conditional mean f(u) in A4. -/
def weight (A : Finset (Fin n)) (X : G → Finset (Fin n)) (h ell : ℕ) (u : G) : ℝ :=
  (∑ T ∈ supersets h A, coeff ell (X u \ T).card) / (supersets h A).card

/-- Convert the true missing-count sum to the auxiliary-slot calculation.
    Only the equality of the number of nonzero groups and the number of
    outside coordinates is required. -/
theorem weight_eq (A : Finset (Fin n)) (X : G → Finset (Fin n)) (h ell : ℕ)
    (I₀ : Finset I) (aux : I → Fin n)
    (hin : Set.InjOn aux ↑I₀) (ha : ∀ i ∈ I₀, aux i ∉ A)
    (hc : ∀ u, (X u \ A).card = misses L I₀ u) (u : G) :
    weight A X h ell u = (∑ T ∈ supersets h A, coeff ell
      (misses L (I₀.filter (fun i => aux i ∉ T)) u)) / (supersets h A).card := by
  unfold weight
  rw [← remap L A (X u \ A) h ell I₀ aux u hin ha
    (fun _ hm => (mem_sdiff.mp hm).2) (hc u)]
  congr 1
  refine sum_congr rfl (fun T ht => ?_)
  have hsub := (mem_sup.mp ht).1
  have heq : (X u \ A) \ T = X u \ T := by
    ext y
    simp only [mem_sdiff]
    exact ⟨fun v => ⟨v.1.1,v.2⟩,fun v => ⟨⟨v.1,fun z => v.2 (hsub z)⟩,v.2⟩⟩
  rw [heq]

/-- Full A4 half bound. The base label is A, the initial family is X,
    and each u has one new coordinate for every nonzero block. -/
theorem half_averaged [Fintype G] (A : Finset (Fin n)) (X : G → Finset (Fin n))
    (h ell : ℕ) (I₀ : Finset I) (hn : 0 < n) (hsize : I₀.card ≤ n-A.card)
    (hc : ∀ u, (X u \ A).card = misses L I₀ u)
    (p : G →+ H) (y : H) (hy : y ≠ 0) :
    (∑ u ∈ univ.filter (fun u => p u = y), weight A X h ell u) ≤
      (∑ u, weight A X h ell u) / 2 := by
  obtain ⟨E,hE,he⟩ := exists_subset_card_eq (s:=Aᶜ) (n:=I₀.card)
    (by rw [card_compl,Fintype.card_fin]; exact hsize)
  let e := equivOfCardEq he.symm
  let aux (i : I) : Fin n := if hi : i ∈ I₀ then (e ⟨i,hi⟩).1 else ⟨0,hn⟩
  have hin : Set.InjOn aux ↑I₀ := by
    intro i hi j hj hij
    have hi' : i ∈ I₀ := hi
    have hj' : j ∈ I₀ := hj
    simp only [aux, dif_pos hi', dif_pos hj'] at hij
    have eq : e ⟨i,hi'⟩ = e ⟨j,hj'⟩ := Subtype.ext hij
    exact congrArg Subtype.val (e.injective eq)
  have ha : ∀ i ∈ I₀, aux i ∉ A := by
    intro i hi
    simp only [aux,dif_pos hi]
    exact mem_compl.mp (hE (e ⟨i,hi⟩).2)
  simp only [weight_eq L A X h ell I₀ aux hin ha hc, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, sum_comm (s:=univ) (t:=supersets h A), mul_right_comm _ _ ((2:ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sum_mul]
  exact sum_le_sum (fun T _ => by
    rw [← div_eq_mul_inv]; exact half_fixed L _ _ p y hy)

/-- Actual block labels in A1. Different blocks have disjoint code ranges;
    the encoding within each block is injective. -/
def label (S : Finset I) (code : ∀ i, V i → Fin n) (u : G) : Finset (Fin n) :=
  S.image (fun i => code i (L i u))

theorem outside_count (S : Finset I) (code : ∀ i, V i → Fin n)
    (hi : ∀ i ∈ S, Function.Injective (code i))
    (hd : ∀ i ∈ S, ∀ j ∈ S, ∀ a b, code i a = code j b → i=j) (u : G) :
    (label L S code u \ label L S code 0).card = misses L S u := by
  let F := S.filter (fun i => L i u ≠ 0)
  have hf : Set.InjOn (fun i => code i (L i u)) ↑F := by
    intro i hi' j hj' he
    exact hd i (mem_filter.mp hi').1 j (mem_filter.mp hj').1 _ _ he
  have heq : label L S code u \ label L S code 0 =
      F.image (fun i => code i (L i u)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hy
      obtain ⟨i,hS,rfl⟩ := mem_image.mp hm
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hS,?_⟩,rfl⟩
      intro he
      exact hn (mem_image.mpr ⟨i,hS,by simp [he]⟩)
    · intro hy
      obtain ⟨i,hf',rfl⟩ := mem_image.mp hy
      obtain ⟨hS,hne⟩ := mem_filter.mp hf'
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i,hS,rfl⟩,?_⟩
      intro hm
      obtain ⟨j,hj,he⟩ := mem_image.mp hm
      have heq : j=i := hd j hj i hS _ _ he
      subst j
      have bad := hi i hS he
      exact hne (bad.symm.trans (map_zero (L i)))
  rw [heq,card_image_of_injOn hf]
  rfl

/-- The exact nonzero-coordinate estimate in A4, including coordinates
    which do not belong to any block. The integer h is the conditioning
    rank, and ell is the smoothing parameter. -/
theorem coordinate_half [Fintype G] (S : Finset I) (code : ∀ i, V i → Fin n)
    (hi : ∀ i ∈ S, Function.Injective (code i))
    (hd : ∀ i ∈ S, ∀ j ∈ S, ∀ a b, code i a = code j b → i=j)
    (h ell : ℕ) (hn : 0 < n) (hsize : 2*S.card ≤ n)
    (x : Fin n) (hx : x ∉ label L S code 0) :
    (∑ u ∈ univ.filter (fun u => x ∈ label L S code u),
      weight (label L S code 0) (label L S code) h ell u) ≤
      (∑ u, weight (label L S code 0) (label L S code) h ell u)/2 := by
  have hcard : S.card ≤ n-(label L S code 0).card := by
    have hle : (label L S code 0).card ≤ S.card := card_image_le
    omega
  by_cases hex : ∃ i ∈ S, ∃ a, code i a = x
  · obtain ⟨i,hs,a,rfl⟩ := hex
    have ha : a ≠ 0 := by
      intro hz
      exact hx (mem_image.mpr ⟨i,hs,by simp [hz]⟩)
    have heq : univ.filter (fun u => code i a ∈ label L S code u) =
        univ.filter (fun u => L i u = a) := by
      refine filter_congr (fun u _ => ?_)
      constructor
      · intro hp
        obtain ⟨j,hj,he⟩ := mem_image.mp hp
        have hji : j=i := hd j hj i hs _ _ he
        subst j
        exact hi i hs he
      · exact fun hv => mem_image.mpr ⟨i,hs,by simp [hv]⟩
    rw [heq]
    exact half_averaged L _ _ _ _ S hn hcard (outside_count L S code hi hd) (L i) a ha
  · have hempty : univ.filter (fun u => x ∈ label L S code u) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro u hu
      obtain ⟨i,hs,he⟩ := mem_image.mp (mem_filter.mp hu).2
      exact hex ⟨i,hs,L i u,he⟩
    rw [hempty,sum_empty]
    exact div_nonneg (sum_nonneg (fun u _ => div_nonneg
      (sum_nonneg (fun _ _ => (coeff_pos _ _).le)) (by positivity))) (by positivity)

end TreeAudit.Mixture

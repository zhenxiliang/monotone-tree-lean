import TreeAudit.RootBound

/-! One branch of the second level suffices for the extra lower bound at 97.
The other branch may overlap it arbitrarily. We never assume an empty root. -/
namespace TreeAudit.Depth97
open Finset Cutoffs RootBound
open scoped Classical
variable {n d : ℕ} {f : Labels n}

def left : Word 1 := fun _ => false
def right : Word 1 := fun _ => true
def branch (b : Bool) : Word 2 := Fin.snoc (α := fun _ => Bool) left b

theorem branch_parent (b : Bool) : parent (branch b) = left := by
  funext j
  simp [parent,branch]

theorem branch_cases (y : Word 2) :
    parent y = right ∨ ∃ b : Bool, y = branch b := by
  have first : parent y = right ∨ parent y = left := by
    cases h : (parent y) 0 with
    | false => right; funext i; rw [Fin.eq_zero i,h]; rfl
    | true => left; funext i; rw [Fin.eq_zero i,h]; rfl
  rcases first with h|h
  · exact Or.inl h
  right
  refine ⟨y (Fin.last 1),?_⟩
  unfold branch
  rw [← h]
  exact (Fin.snoc_init_self (α:=fun _ => Bool) y).symm

theorem second_ancestor (F : IsLabelling d f) {i : ℕ} (hi : 2 ≤ i) (hd : i ≤ d)
    (x : Word i) : ∃ b : Word 2, f 2 b ⊆ f i x := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨x,Subset.refl _⟩
  | succ i hi ih =>
    obtain ⟨b,hb⟩ := ih (by omega) (parent x)
    exact ⟨b,hb.trans (F.step i hd x).1⟩

/-- Different nonempty child labels have distinct representatives. -/
theorem distinct_marks (F : IsLabelling d f) (hd : 1 ≤ d) :
    ∃ a ∈ f 1 left, ∃ b ∈ f 1 right, a ≠ b := by
  have hne : f 1 left ≠ f 1 right := by
    intro e
    have bad : false = true := congrFun (F.inj 1 hd e) 0
    cases bad
  by_cases h : f 1 left ⊆ f 1 right
  · obtain ⟨a,ha⟩ := card_pos.mp (weight F 1 hd left)
    obtain ⟨b,hb,hb'⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨h,hne⟩)
    exact ⟨a,ha,b,hb,fun e => hb' (e ▸ ha)⟩
  · obtain ⟨a,ha,ha'⟩ := Finset.not_subset.mp h
    obtain ⟨b,hb⟩ := card_pos.mp (weight F 1 hd right)
    exact ⟨a,ha,b,hb,fun e => ha' (e.symm ▸ hb)⟩

/-- Use at most four distinct coordinates. All leaves meet P, and all
meet R away from a. R is padded to four arbitrary coordinates. -/
theorem two_hits (F : IsLabelling d f) (hd : 2 ≤ d) (hn : 4 ≤ n) :
    ∃ (P R : Cube n) (a : Fin n), P.card = 2 ∧ R.card = 4 ∧ a ∈ P ∧ a ∈ R ∧
      ∀ x : Word d, (∃ i ∈ P, i ∈ f d x) ∧ (∃ i ∈ R, i ≠ a ∧ i ∈ f d x) := by
  obtain ⟨a,ha,b,hb,hab⟩ := distinct_marks F (by omega)
  have take (j : Bool) : ∃ v ∈ f 2 (branch j), v ∉ f 1 left := by
    have h := F.step 1 hd (branch j)
    rw [branch_parent] at h
    exact exists_of_ssubset h
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice take
  let P : Cube n := {a,b}
  have hc : P.card = 2 := card_pair hab
  have hh : (P ∪ univ.image p).card ≤ 4 := by
    have sz : (univ.image p).card ≤ 2 := card_image_le.trans (by simp)
    exact (card_union_le _ _).trans (by omega)
  have hu : 4 ≤ (univ : Cube n).card := by simpa only [card_univ,Fintype.card_fin] using hn
  obtain ⟨R,hr,_,hR⟩ := exists_subsuperset_card_eq (subset_univ _) hh hu
  have hpr : P ⊆ R := subset_union_left.trans hr
  have hap : a ∈ P := by simp [P]
  have hbp : b ∈ P := by simp [P]
  refine ⟨P,R,a,hc,hR,hap,hpr hap,?_⟩
  intro x
  obtain ⟨y,hy⟩ := second_ancestor F hd le_rfl x
  have hpref := (F.step 1 hd y).1
  rcases branch_cases y with h|⟨j,rfl⟩
  · rw [h] at hpref
    have inx := hy (hpref hb)
    exact ⟨⟨b,hbp,inx⟩,⟨b,hpr hbp,hab.symm,inx⟩⟩
  · rw [branch_parent] at hpref
    have hi : p j ∈ R := hr (mem_union_right _ (mem_image_of_mem p (mem_univ j)))
    exact ⟨⟨a,hap,hy (hpref ha)⟩,⟨p j,hi,fun e => (hp j).2 (e.symm ▸ ha),hy (hp j).1⟩⟩


def tail (P : Cube n) (t : ℕ) : Finset (Cube n) :=
  (Icc t P.card).biUnion (fun k => P.powersetCard k)

theorem tail_iff {P A : Cube n} {t : ℕ} :
    A ∈ tail P t ↔ A ⊆ P ∧ t ≤ A.card := by
  constructor
  · intro h
    obtain ⟨k,hk,ha⟩ := mem_biUnion.mp h
    obtain ⟨hsub,hsize⟩ := mem_powersetCard.mp ha
    rw [hsize]
    exact ⟨hsub,(mem_Icc.mp hk).1⟩
  · rintro ⟨hsub,hcard⟩
    exact mem_biUnion.mpr ⟨A.card,mem_Icc.mpr ⟨hcard, card_le_card hsub⟩,
      mem_powersetCard.mpr ⟨hsub,rfl⟩⟩

/-- Three pairwise disjoint classes: actual leaves, all sets avoiding
both root marks, and sets meeting the four marked coordinates only in a. -/
theorem two_level_bound (he : Embeds d n) (hd : 2 ≤ d) (hn : 4 ≤ n) :
    2^d + G (n-2) d + G (n-4) (d-1) ≤ G n d := by
  obtain ⟨f,F⟩ := he
  obtain ⟨P,R,a,hP,hR,ha,hra,hit⟩ := two_hits F hd hn
  let U := univ.image (f d)
  let V := tail Pᶜ d
  let W := tail Rᶜ (d-1)
  let X := W.image (insert a)
  have notin (A : Cube n) (h : A ∈ W) : a ∉ A :=
    fun h' => (mem_compl.mp ((tail_iff.mp h).1 h')) hra
  have hu : U.card = 2^d := by
    unfold U
    rw [card_image_of_injective _ (F.inj _ le_rfl),card_univ]
    simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  have hv : V.card = G (n-2) d := by
    unfold V tail
    rw [tail_ground,card_compl,Fintype.card_fin,hP]
  have hx : X.card = G (n-4) (d-1) := by
    have inj : Set.InjOn (insert a : Cube n → Cube n) W := by
      intro A hA B hB eq
      have z := congrArg (fun s : Cube n => s.erase a) eq
      dsimp at z
      rwa [erase_insert (notin _ hA),erase_insert (notin _ hB)] at z
    unfold X
    rw [card_image_of_injOn inj]
    unfold W tail
    rw [tail_ground,card_compl,Fintype.card_fin,hR]
  have uv : Disjoint U V := by
    apply disjoint_left.mpr
    intro A hA h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    obtain ⟨i,hi,hix⟩ := (hit x).1
    exact (mem_compl.mp ((tail_iff.mp h).1 hix)) hi
  have ux : Disjoint U X := by
    apply disjoint_left.mpr
    intro A hA h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    obtain ⟨i,hi,hne,hix⟩ := (hit x).2
    obtain ⟨B,hB,hBx⟩ := mem_image.mp h
    rw [← hBx] at hix
    have hib : i ∈ B := (mem_insert.mp hix).resolve_left hne
    exact (mem_compl.mp ((tail_iff.mp hB).1 hib)) hi
  have vx : Disjoint V X := by
    apply disjoint_left.mpr
    intro A hA h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    exact (mem_compl.mp ((tail_iff.mp hA).1 (mem_insert_self a B))) ha
  have sub : U ∪ V ∪ X ⊆ tail (univ : Cube n) d := by
    intro A hA
    refine tail_iff.mpr ⟨subset_univ _,?_⟩
    rcases mem_union.mp hA with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨x,_,rfl⟩ := mem_image.mp h
        exact weight F _ le_rfl x
      · exact (tail_iff.mp h).2
    · obtain ⟨B,hB,rfl⟩ := mem_image.mp h
      rw [card_insert_of_not_mem (notin _ hB)]
      have := (tail_iff.mp hB).2
      omega
  have bound := card_le_card sub
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ux,vx⟩),
      card_union_of_disjoint uv,hu,hv,hx] at bound
  unfold tail at bound
  rwa [tail_ground,card_univ,Fintype.card_fin] at bound

/-- Compare symbolic dimensions first, so the kernel never expands a large
interval of binomial coefficients during unification. -/
theorem lifted_threshold (hd : 2 ≤ d) (hn : 4 ≤ n) (hnd : d ≤ n-2) (hn' : d-1 ≤ n-4)
    (cut : threshold d = n)
    (test : partialSum n (n-d+1) <
      2^d + partialSum (n-2) (n-2-d+1) + partialSum (n-4) (n-4-(d-1)+1)) :
    n+1 ≤ dimension d := by
  rw [← tail_spec hnd,← tail_spec hn',← tail_spec (show d ≤ n by omega)] at test
  have lower := lower_bound d
  rw [cut] at lower
  rcases lower.eq_or_lt with e|h
  · have he := dimension_spec d
    rw [← e] at he
    exact False.elim ((not_le_of_gt test) (two_level_bound he hd hn))
  · exact h

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem depth97_lower : 128 ≤ dimension 97 :=
  lifted_threshold (n:=127) (by decide) (by decide) (by decide) (by decide)
    Cutoffs.depth97 (by decide +kernel)

end TreeAudit.Depth97

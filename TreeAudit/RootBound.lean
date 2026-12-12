import TreeAudit.Cutoffs

/-! Root-edge exclusion using actual labelled trees. The root need not be empty,
and marked coordinates chosen on the two outgoing edges may coincide. -/
namespace TreeAudit.RootBound
open Finset Cutoffs
open scoped Classical

variable {d n : ℕ} {f : Labels n}

theorem first_ancestor (F : IsLabelling d f) {i : ℕ} (hi : 1 ≤ i) (hd : i ≤ d)
    (x : Word i) : ∃ b : Word 1, f 1 b ⊆ f i x := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨x,Subset.refl _⟩
  | succ i hi ih =>
    obtain ⟨b,hb⟩ := ih (by omega) (parent x)
    exact ⟨b,hb.trans (F.step i hd x).1⟩

/-- Every leaf meets the set of marked coordinates, of cardinality at most two. -/
theorem root_marks (F : IsLabelling d f) (hd : 1 ≤ d) :
    ∃ p : Word 1 → Fin n,
      (∀ b, p b ∈ f 1 b ∧ p b ∉ f 0 (parent b)) ∧
      (univ.image p).card ≤ 2 ∧
      ∀ x : Word d, ∃ a ∈ univ.image p, a ∈ f d x := by
  have choose (b : Word 1) : ∃ a ∈ f 1 b, a ∉ f 0 (parent b) :=
    exists_of_ssubset (F.step 0 hd b)
  obtain ⟨p,hp⟩ := Classical.axiomOfChoice choose
  refine ⟨p,hp,?_,?_⟩
  · have h : (univ : Finset (Word 1)).card = 2 := by
      simp [Word,Fintype.card_fun]
    exact card_image_le.trans h.le
  · intro x
    obtain ⟨b,hb⟩ := first_ancestor F hd le_rfl x
    exact ⟨p b,mem_image_of_mem _ (mem_univ b),hb (hp b).1⟩

/-- The full tail on an arbitrary subground, including the case d exceeds
the number of available coordinates. -/
theorem tail_ground (Gnd : Cube n) (k : ℕ) :
    ((Icc k Gnd.card).biUnion fun r => Gnd.powersetCard r).card = G Gnd.card k := by
  have hd : (↑(Icc k Gnd.card) : Set ℕ).PairwiseDisjoint
      (fun r => Gnd.powersetCard r) := by
    intro a _ b _ hne
    apply disjoint_left.mpr
    intro z ha hb
    exact hne ((mem_powersetCard.mp ha).2.symm.trans (mem_powersetCard.mp hb).2)
  rw [card_biUnion hd]
  simp only [G,card_powersetCard]

/-- Root exclusion inequality for the jump model. -/
theorem root_bound (he : Embeds d n) (hd : 1 ≤ d) (hn : 2 ≤ n) :
    2^d + G (n-2) d ≤ G n d := by
  obtain ⟨f,hf⟩ := he
  obtain ⟨p,_,hc,hit⟩ := root_marks hf hd
  have hu : 2 ≤ (univ : Cube n).card := by simpa only [card_univ,Fintype.card_fin] using hn
  obtain ⟨R,hp,_,hR⟩ := exists_subsuperset_card_eq (subset_univ _) hc hu
  let B := Rᶜ
  have hB : B.card = n-2 := by unfold B; rw [card_compl,hR,Fintype.card_fin]
  let leaves := univ.image (f d)
  let missed := (Icc d B.card).biUnion fun r => B.powersetCard r
  have hleaves : leaves.card = 2^d := by
    unfold leaves
    rw [card_image_of_injective _ (hf.inj _ le_rfl),card_univ]
    simp only [Word,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  have hmissed : missed.card = G (n-2) d := (tail_ground B d).trans (by rw [hB])
  have full (s : Cube n) (hs : d ≤ s.card) :
      s ∈ (Icc d n).biUnion (fun k => (univ : Cube n).powersetCard k) :=
    mem_biUnion.mpr ⟨s.card,mem_Icc.mpr ⟨hs,by
      simpa only [Fintype.card_fin] using card_le_univ s⟩,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have disj : Disjoint leaves missed := by
    apply disjoint_left.mpr
    intro s hs hm
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    obtain ⟨a,ha,hx⟩ := hit x
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hm
    exact (mem_compl.mp ((mem_powersetCard.mp hk).1 hx)) (hp ha)
  have sub : leaves ∪ missed ⊆
      (Icc d n).biUnion (fun k => (univ : Cube n).powersetCard k) := by
    intro s hs
    apply full
    rcases mem_union.mp hs with h|h
    · obtain ⟨x,_,rfl⟩ := mem_image.mp h
      exact weight hf d le_rfl x
    · obtain ⟨k,hk,hm⟩ := mem_biUnion.mp h
      rw [(mem_powersetCard.mp hm).2]
      exact (mem_Icc.mp hk).1
  have out := card_le_card sub
  rwa [card_union_of_disjoint disj,hleaves,hmissed,layerUnionCard] at out

theorem strict_at_threshold (hd : 1 ≤ d) (hn : 2 ≤ n) (hnd : d ≤ n-2)
    (cut : threshold d = n)
    (test : partialSum n (n-d+1) < 2^d + partialSum (n-2) (n-2-d+1)) :
    n+1 ≤ dimension d := by
  rw [← tail_spec hnd,← tail_spec (show d ≤ n by omega)] at test
  have lower := lower_bound d
  rw [cut] at lower
  rcases lower.eq_or_lt with e|h
  · have he := dimension_spec d
    rw [← e] at he
    exact False.elim ((not_le_of_gt test) (root_bound he hd hn))
  · exact h

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem depth87_lower : 115 ≤ dimension 87 :=
  strict_at_threshold (n:=114) (by decide) (by decide) (by decide)
    Cutoffs.depth87 (by decide +kernel)

theorem depth14_threshold : threshold 14 = 19 :=
  Cutoffs.test 14 19 (by decide) (by decide +kernel) (by decide +kernel)

theorem depth14_lower : 20 ≤ dimension 14 :=
  strict_at_threshold (n:=19) (by decide) (by decide) (by decide)
    depth14_threshold (by decide +kernel)

end TreeAudit.RootBound

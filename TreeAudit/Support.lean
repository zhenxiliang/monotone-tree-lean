import TreeAudit.Geometry

/-! A10. The separate counts for endpoints and for first-step coordinates.
A single wall is the column selected by one possible outside coordinate. -/
namespace TreeAudit.Route.Tag
open Finset Assemble Incidence
noncomputable section
open scoped Classical

variable {n : ℕ} {p : Plan n} {b : Tag n} {A S X : Cube n}

def childrenLimit (v l : ℕ) (inner : Prop) [Decidable inner] :=
  if inner then v+l else v+1

def endsLimit (v l : ℕ) (inner : Prop) [Decidable inner] :=
  if inner then v*l else v+1

theorem via_erase {Y : Cube n} (hy : Y ⊆ S) (he : S.card=Y.card+1) :
    ∃ z ∈ S, z ∉ Y ∧ S.erase z = Y := by
  have hc : (S \ Y).card = 1 := by rw [card_sdiff hy,he];omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  have eq := mem_sdiff.mp (show z ∈ S \ Y by rw [hz]; simp)
  refine ⟨z,eq.1,eq.2,?_⟩
  ext y
  rw [mem_erase]
  constructor
  · rintro ⟨hne,hys⟩
    by_contra missing
    have hh : y ∈ S \ Y := mem_sdiff.mpr ⟨hys,missing⟩
    rw [hz] at hh
    exact hne (mem_singleton.mp hh)
  · exact fun h => ⟨fun e => eq.2 (e ▸ h),hy h⟩

theorem outside_support (hb : b ∈ targets p) (hne : (b.ends A).Nonempty) (out : ¬ b.inside A) :
    ∃ S ∈ b.walls, A ⊆ S ∧ b.starts A ⊆ S \ A ∧
      b.ends A ⊆ (S \ A).image (fun y => S.erase y) := by
  obtain ⟨X,hX⟩ := hne
  obtain ⟨_,hAX,_,S,hS,hXS⟩ := mem_ends.mp hX
  have hAS := Subset.trans hAX hXS
  have all (Y) (hY : Y ∈ b.ends A) : Y ⊆ S := by
    obtain ⟨_,ay,_,T,ht,sub⟩ := mem_ends.mp hY
    rwa [unique_wall hb out hS hAS ht (Subset.trans ay sub)]
  refine ⟨S,hS,hAS,?_,?_⟩
  · exact biUnion_subset.mpr fun Y hY => sdiff_subset_sdiff (all Y hY) (Subset.refl _)
  · intro Y hY
    obtain ⟨y,hys,hnot,e⟩ := via_erase (all Y hY)
      (by rw [(mem_ends.mp hY).1,wall_size hb hS])
    exact mem_image.mpr ⟨y, mem_sdiff.mpr ⟨hys,fun ha => hnot ((mem_ends.mp hY).2.1 ha)⟩, e⟩

theorem inside_ends (hb : b ∈ targets p) (inC : b.inside A) :
    b.ends A ⊆ b.walls.biUnion (fun S => (b.center \ A).image (fun y => S.erase y)) := by
  intro X hX
  obtain ⟨hcard,hax,_,S,hs,sub⟩ := mem_ends.mp hX
  obtain ⟨y,hys,hnot,e⟩ := via_erase sub (by rw [hcard,wall_size hb hs])
  have hu := wall_eq_union hb (inside_iff.mp inC).1 hX hs sub
  rw [hu] at hys
  have yc := (mem_union.mp hys).resolve_right hnot
  exact mem_biUnion.mpr ⟨S,hs,mem_image.mpr ⟨y,mem_sdiff.mpr ⟨yc,fun h => hnot (hax h)⟩,e⟩⟩

theorem inside_starts :
    b.starts A ⊆ (b.center \ A) ∪ b.walls.biUnion (fun S => S \ b.center) := by
  intro y hy
  obtain ⟨X,hX,h⟩ := mem_biUnion.mp hy
  obtain ⟨S,hs,sub⟩ := (mem_ends.mp hX).2.2.2
  obtain ⟨hyx,hnot⟩ := mem_sdiff.mp h
  by_cases c : y ∈ b.center
  · exact mem_union_left _ (mem_sdiff.mpr ⟨c,hnot⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨S,hs,mem_sdiff.mpr ⟨sub hyx,c⟩⟩)

theorem counts (hb : b ∈ targets p) (hA : A.card ≤ b.due) :
    (b.ends A).card ≤ endsLimit (b.due-A.card) (width n b.due b.length) (b.inside A) ∧
    (b.starts A).card ≤ childrenLimit (b.due-A.card) (width n b.due b.length) (b.inside A) := by
  rw [← wall_count hb, endsLimit, childrenLimit]
  by_cases inside : b.inside A
  · rw [if_pos inside,if_pos inside]
    obtain ⟨m,ac⟩ := inside_iff.mp inside
    have count : (b.center \ A).card = b.due-A.card := by rw [card_sdiff ac,center_level m]
    constructor
    · refine (card_le_card (inside_ends hb inside)).trans ?_
      rw [mul_comm]
      exact card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans count.le
    · refine (card_le_card inside_starts).trans (le_trans (card_union_le _ _) ?_)
      rw [count]
      apply Nat.add_le_add_left
      simpa using card_biUnion_le_card_mul b.walls (fun S => S \ b.center) 1
        (fun S hs => by
          obtain ⟨hc,he⟩ := mem_upper.mp (wall_upper hb m hs)
          rw [card_sdiff hc,he]; omega)
  rw [if_neg inside,if_neg inside]
  by_cases empty : (b.ends A).Nonempty
  · obtain ⟨S,hs,ha,sub1,sub2⟩ := outside_support hb empty inside
    have count : (S \ A).card=b.due-A.card+1 := by
      rw [card_sdiff ha,wall_size hb hs];omega
    exact ⟨(card_le_card sub2).trans (card_image_le.trans count.le),
      (card_le_card sub1).trans count.le⟩
  · simp [starts,not_nonempty_iff_eq_empty.mp empty]

/-- The initial bound for grouped columns counts at most v+1 choices
for each fixed column containing the given starting label. -/
theorem roof_fiber (hb : b ∈ targets p) (_he : b.grouped)
    (hS : S ∈ b.walls) (ha : A ⊆ S) (hi : A.card ≤ b.due) :
    ((b.ends A).filter (fun X => b.roof X=S)).card ≤ b.due - A.card + 1 := by
  have sub : (b.ends A).filter (fun X => b.roof X=S) ⊆
      (S \ A).image (fun y => S.erase y) := by
    intro X hx
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    have xs := b.roof_extends X
    rw [eq] at xs
    obtain ⟨y,hy,hnot,e⟩ := via_erase xs (by rw [wall_size hb hS,(mem_ends.mp mem).1])
    exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,fun h => hnot ((mem_ends.mp mem).2.1 h)⟩,e⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_sdiff ha,wall_size hb hS];omega

theorem total_open (hb : b ∈ targets p) (ungrouped : ¬ b.grouped) :
    (b.ends ∅).card ≤ (if b.length = 1 then b.due+1 else (n-b.due)*b.due) := by
  have v := (valid_tag hb).2.2
  cases b with
  | group => exact False.elim (ungrouped trivial)
  | hall C =>
    have hi : (Tag.hall C).inside ∅ := empty_subset C
    simpa only [endsLimit,if_pos hi,card_empty, length,width,if_true,Nat.sub_zero,due,
      Nat.zero_ne_one, if_false,mul_comm]
      using (counts hb (show (∅ : Cube n).card ≤ _ by simp)).1
  | single S =>
    have ho : ¬ (Tag.single S).inside ∅ := by simp [inside]
    simpa only [endsLimit,if_neg ho,card_empty,length,if_true,Nat.sub_zero]
      using (counts hb (show (∅ : Cube n).card ≤ _ by simp)).1

end
end TreeAudit.Route.Tag

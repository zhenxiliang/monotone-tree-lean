import TreeAudit.Budget

/-! Terminal supports, geometry of column groups, and exact endpoint weights. -/
namespace TreeAudit.Route.Tag
open Finset Assemble Incidence
noncomputable section
open scoped Classical

variable {n t : ℕ} {p : Plan n} {b : Tag n} {A S X : Cube n}

def walls : Tag n → Family n
  | .single S => {S}
  | .group _ T => T
  | .hall C => upper C

def inside : Tag n → Cube n → Prop
  | .single _, _ => False
  | .group C _, A => A ⊆ C
  | .hall C, A => A ⊆ C

def center : Tag n → Cube n
  | .single S => S
  | .group C _ => C
  | .hall C => C

def multi : Tag n → Prop
  | .single _ => False
  | _ => True

def grouped : Tag n → Prop
  | .group _ _ => True
  | _ => False

/-- The endpoints of a target lying above A. -/
def ends (b : Tag n) (A : Cube n) : Family n :=
  (level n b.due).filter (fun X => A ⊆ X ∧ ¬b.inside X ∧ ∃ S ∈ b.walls, X ⊆ S)

/-- First-step coordinates leading to at least one relevant endpoint. -/
def starts (b : Tag n) (A : Cube n) : Cube n :=
  (b.ends A).biUnion (fun X => X \ A)

def roof (b : Tag n) (X : Cube n) := if b.grouped then b.center ∪ X else X

def height (b : Tag n) := b.due + if b.grouped then 1 else 0

def width (n t l : ℕ) := if l=0 then n-t else l

theorem inside_iff : b.inside A ↔ b.multi ∧ A ⊆ b.center := by
  cases b <;> simp [inside,multi,center]

theorem inside_down (h : b.inside S) (hAS : A ⊆ S) : b.inside A :=
  inside_iff.mpr ⟨(inside_iff.mp h).1,Subset.trans hAS (inside_iff.mp h).2⟩

theorem mem_ends :
    X ∈ b.ends A ↔ X.card=b.due ∧ A ⊆ X ∧ ¬b.inside X ∧ ∃ S ∈ b.walls, X ⊆ S := by
  simp only [ends,mem_filter,mem_level]

theorem mem_starts :
    X ∈ b.ends A → ∀ y ∈ X \ A, y ∈ b.starts A :=
  fun h _ hy => mem_biUnion.mpr ⟨X,h,hy⟩

theorem wall_count (hb : b ∈ targets p) : b.walls.card = width n b.due b.length := by
  have hh := (valid_tag hb).2.2
  cases b with
  | single => simp [walls,width,length]
  | hall => simp [walls,due,width,length,card_upper]
  | group C T =>
    have hsz : 2 ≤ T.card := hh.2.1
    simp [walls,width,length,show T.card ≠ 0 by omega]

theorem wall_upper (hb : b ∈ targets p) (m : b.multi) :
    b.walls ⊆ upper b.center := by
  have v := (valid_tag hb).2.2
  cases b with
  | single => exact False.elim m
  | hall => exact Subset.rfl
  | group => exact v.2.2.2.2

theorem center_level (m : b.multi) : b.center.card=b.due := by
  cases b with
  | single => exact False.elim m
  | hall | group => rfl

theorem wall_size (hb : b ∈ targets p) (hs : S ∈ b.walls) : S.card=b.due+1 := by
  by_cases m : b.multi
  · exact (mem_upper.mp (wall_upper hb m hs)).2.trans (congrArg Nat.succ (center_level m))
  have v := (valid_tag hb).2.2
  cases b with
  | single T =>
    rw [walls,mem_singleton] at hs
    rw [hs,due]
    exact (Nat.sub_add_cancel v.1).symm
  | hall | group => exact False.elim (m trivial)

theorem unique_wall (hb : b ∈ targets p) (out : ¬ b.inside A)
    (hs : S ∈ b.walls) (hAS : A ⊆ S) {T : Cube n}
    (ht : T ∈ b.walls) (hAT : A ⊆ T) : S = T := by
  by_cases m : b.multi
  · have fail : ¬ A ⊆ b.center := fun h => out (inside_iff.mpr ⟨m,h⟩)
    obtain ⟨x,hx,hout⟩ := Finset.not_subset.mp fail
    have one (W : Cube n) (hw : W ∈ b.walls) (includes : A ⊆ W) : W=insert x b.center := by
      obtain ⟨h1,h2⟩ := mem_upper.mp (wall_upper hb m hw)
      exact (eq_of_subset_of_card_le (insert_subset (includes hx) h1)
        (by rw [h2,card_insert_of_not_mem hout])).symm
    exact (one _ hs hAS).trans (one _ ht hAT).symm
  cases b with
  | single => exact (mem_singleton.mp hs).trans (mem_singleton.mp ht).symm
  | hall | group => exact False.elim (m trivial)

theorem outside_one (hb : b ∈ targets p) (m : b.multi) (hx : X ∈ b.ends A) :
    (X \ b.center).card = 1 := by
  obtain ⟨_,_,out,S,hs,sub⟩ := mem_ends.mp hx
  have fail : ¬X ⊆ b.center := fun h => out (inside_iff.mpr ⟨m,h⟩)
  have pos := card_pos.mpr (sdiff_nonempty.mpr fail)
  have le := card_le_card (sdiff_subset_sdiff sub (Subset.refl b.center))
  obtain ⟨h1,h2⟩ := mem_upper.mp (wall_upper hb m hs)
  rw [card_sdiff h1,h2] at le
  omega

theorem wall_eq_union (hb : b ∈ targets p) (m : b.multi) (hx : X ∈ b.ends A)
    (hs : S ∈ b.walls) (sub : X ⊆ S) : S=b.center ∪ X := by
  have hX : S ∈ upper X :=
    mem_upper.mpr ⟨sub,by rw [(mem_ends.mp hx).1,wall_size hb hs]⟩
  have ne : b.center ≠ X := by
    intro he
    exact (mem_ends.mp hx).2.2.1 (inside_iff.mpr ⟨m,he.symm.le⟩)
  exact common_eq_union ne (mem_inter.mpr ⟨wall_upper hb m hs,hX⟩)

theorem roof_wall (hb : b ∈ targets p) (group : b.grouped) (hx : X ∈ b.ends A) :
    b.roof X ∈ b.walls := by
  obtain ⟨S,hs,hsub⟩ := (mem_ends.mp hx).2.2.2
  have m : b.multi := by cases b <;> simp_all only [grouped,multi]
  rw [roof,if_pos group,← wall_eq_union hb m hx hs hsub]
  exact hs

theorem roof_size (hb : b ∈ targets p) (hx : X ∈ b.ends A) : (b.roof X).card=b.height := by
  unfold height
  split
  · rename_i hg; exact wall_size hb (roof_wall hb hg hx)
  · rename_i hg; rw [roof,if_neg hg,Nat.add_zero]; exact (mem_ends.mp hx).1

theorem due_le (b : Tag n) : b.due ≤ b.height := by unfold height;omega

theorem height_le (hb : b ∈ targets p) : b.height ≤ p.stop := by
  have v := valid_tag hb
  cases b with
  | group => simpa only [height,grouped,if_true] using (Nat.succ_le_of_lt v.2.2.1)
  | hall | single => simpa [height,grouped] using v.2.1

theorem roof_extends (b : Tag n) (X : Cube n) : X ⊆ b.roof X := by
  rw [roof];split <;> [exact subset_union_right;exact Subset.rfl]

theorem signal_formula (H : Cube n → ℝ) (hb : b ∈ targets p) (hA : A.card=b.due)
    (pos : 0 < H A) :
    b.signal H A = if A ∈ b.ends A then H (b.roof A)/H A else 0 := by
  by_cases hx : A ∈ b.ends A
  · rw [if_pos hx]
    obtain ⟨_,_,out,S,hs,hAS⟩ := mem_ends.mp hx
    have inc : S ∈ upper A := mem_upper.mpr ⟨hAS,by rw [hA,wall_size hb hs]⟩
    cases b with
    | single S' =>
      rw [walls,mem_singleton] at hs
      subst S'
      simp [signal,inc,roof,grouped,pos.ne']
    | hall C =>
      have ex : (A \ C).card = 1 := outside_one hb trivial hx
      simp [signal,ex,roof,grouped,pos.ne']
    | group C T =>
      have ne : A≠C := fun e => out (show A ⊆ C from e.le)
      have pair := wall_eq_union hb (by trivial) hx hs hAS
      have only : ∑ D ∈ T, weight H A D = weight H A S := by
        refine sum_eq_single_of_mem S hs ?_
        intro D hd dne
        have hnot : D ∉ upper A := fun hd' => dne (unique_wall hb out hd (mem_upper.mp hd').1 hs hAS)
        simp [weight,hnot]
      rw [signal,if_neg ne,only,weight,if_pos inc,roof,if_pos (by trivial),pair,center]
  rw [if_neg hx]
  cases b with
  | single S =>
    have no : S ∉ upper A := fun h => hx (mem_ends.mpr
      ⟨hA,Subset.rfl,by simp [inside],S,mem_singleton_self _,(mem_upper.mp h).1⟩)
    simp [signal,no]
  | hall C =>
    have no : (A \ C).card ≠ 1 := by
      intro e
      obtain ⟨y,hy⟩ := card_eq_one.mp e
      have h1 := mem_sdiff.mp (show y ∈ A \ C by rw [hy];simp)
      refine hx (mem_ends.mpr ⟨hA,Subset.rfl,
        fun h => h1.2 (h h1.1),insert y C,mem_image_of_mem _ (mem_compl.mpr h1.2),?_⟩)
      intro z hz
      by_cases c : z ∈ C
      · exact mem_insert_of_mem c
      have hz' : z ∈ A \ C := mem_sdiff.mpr ⟨hz,c⟩
      rw [hy] at hz';exact mem_insert.mpr (Or.inl (mem_singleton.mp hz'))
    simp [signal,no]
  | group C T =>
    rw [signal]
    split
    · rfl
    rename_i ne
    apply sum_eq_zero
    intro D hd
    have no : D ∉ upper A := by
      intro inc
      apply hx
      refine mem_ends.mpr ⟨hA,Subset.rfl,?_,D,hd,(mem_upper.mp inc).1⟩
      exact fun h => ne (eq_of_subset_of_card_le h hA.ge)
    simp [weight,no]

end
end TreeAudit.Route.Tag

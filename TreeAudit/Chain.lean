import TreeAudit.Assemble

/-!
A8-A9: what a verified local certificate for a succession of layers must provide.
The hypotheses select a small-potential partial matching before any repair.
The proof constructs the full labelling and keeps exactly that designated output.
-/
namespace TreeAudit.Chain
open Finset Hall Assemble Incidence
noncomputable section
variable {n t : ℕ} {F G D : Family n}

def marked (F G : Family n) : Finset (↥F) :=
  univ.filter fun p => p.val ∈ G

theorem marked_complement (F G : Family n) :
    ((univ : Finset (↥F)) \ marked F G).card ≤ (F \ G).card := by
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro p hp
  have h := (mem_sdiff.mp hp).2
  exact mem_sdiff.mpr ⟨p.property,fun a => h (mem_filter.mpr ⟨mem_univ p,a⟩)⟩

def Picked (F G D : Family n) (beta : ℕ) : Prop :=
  ∃ good : Finset (↥F), good ⊆ marked F G ∧ (marked F G \ good).card < beta ∧
    ∃ m : ↥good × Bool → Cube n, Function.Injective m ∧
      (∀ p, m p ∈ upper p.1.val.val) ∧ D = univ.image m

theorem fill {e beta : ℕ}
    (real : Realized n t F) (loss : (F \ G).card ≤ e) (gap : 2 ≤ n-t)
    (picked : Picked F G D beta)
    (budget : (e=0 ∧ beta=1) ∨ ∃ a : ℝ, 0 < a ∧ Budget n t e G a false) :
    ∃ F', Realized n (t+1) F' ∧ D ⊆ F' ∧ (F' \ D).card ≤ 2*(e+beta-1) := by
  obtain ⟨good,hgood,hbad,m,hinj,legal,rfl⟩ := picked
  have hmark := (marked_complement F G).trans loss
  rcases budget with ⟨rfl,rfl⟩ | ⟨a,ha,hb⟩
  · have hu : ∀ A : ↥F, A ∈ good := by
      intro A
      by_contra H
      by_cases h : A ∈ marked F G
      · have pos := card_pos.mpr (show (marked F G \ good).Nonempty from
          ⟨A,mem_sdiff.mpr ⟨h,H⟩⟩)
        omega
      · have pos := card_pos.mpr (show ((univ : Finset (↥F)) \ marked F G).Nonempty from
          ⟨A,mem_sdiff.mpr ⟨mem_univ A,h⟩⟩)
        omega
    let f : ↥F × Bool → ↥good × Bool := fun p => (⟨p.1,hu p.1⟩,p.2)
    have hf : Function.Injective f := by
      intro x y h
      exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun p : ↥good × Bool => p.2) h)
    have im : univ.image (m ∘ f) = univ.image m := by
      ext B
      constructor
      · intro h
        obtain ⟨p,_,rfl⟩ := mem_image.mp h
        exact mem_image_of_mem m (mem_univ (f p))
      · intro h
        obtain ⟨⟨⟨p,hp⟩,b⟩,_,rfl⟩ := mem_image.mp h
        exact mem_image.mpr ⟨(p,b),mem_univ _,rfl⟩
    have ht := unit_step real (m ∘ f) (hinj.comp hf) (fun p => legal (f p))
    rw [im] at ht
    exact ⟨_,ht,Subset.rfl,by simp⟩
  · have info := realized_info real
    have hall := hall_on_subtype gap info.1 info.2.le loss ha hb
    obtain ⟨f,hf,hlegal,hsub,hsize⟩ := Repair.repair_bound
      (fun A : ↥F => upper A.val) hall (marked F G) good hgood e beta hmark hbad m hinj legal
    have hbeta : 1 ≤ beta := by omega
    rw [← Nat.add_sub_assoc hbeta] at hsize
    exact ⟨_,unit_step real f hf hlegal,hsub,hsize⟩

/-- Local-to-global reduction. No assumption that a partial matching extends
or that a final Hall obstruction is small; both facts are proved above.
The invariant and the existence of low-potential selections remain inputs. -/
theorem from_invariant {j h : ℕ} (hj : j ≤ h) (gap : 2 ≤ n-h)
    (e beta : ℕ → ℕ) (invariant : ℕ → Family n → Prop)
    (base : ∃ A, Realized n j A ∧ invariant j A)
    (cap : ∀ i, j ≤ i → i < h → 2*(e i+beta i-1) ≤ e (i+1))
    (localChoice : ∀ i, j ≤ i → i < h → ∀ A B,
      Realized n i A → B ⊆ A → (A \ B).card ≤ e i → invariant i B →
      ((e i=0 ∧ beta i=1) ∨ ∃ a : ℝ, 0 < a ∧ Budget n i (e i) B a false) ∧
      ∃ C, Picked A B C (beta i) ∧ invariant (i+1) C)
    (finalBudget : ∀ B, invariant h B →
      ∃ a : ℝ, 0 < a ∧ Budget n h (e h) B a true) :
    Embeds (h+1) n := by
  have inductionH (i : ℕ) (lo : j ≤ i) (hi : i ≤ h) :
      ∃ A B, Realized n i A ∧ B ⊆ A ∧ (A \ B).card ≤ e i ∧ invariant i B := by
    induction i,lo using Nat.le_induction with
    | base =>
      obtain ⟨A,real,hA⟩ := base
      exact ⟨A,A,real,Subset.rfl,by simp,hA⟩
    | succ i le ih =>
      obtain ⟨A,B,real,sub,loss,low⟩ := ih (by omega)
      obtain ⟨bud,C,matchC,hC⟩ := localChoice i le hi A B real sub loss low
      obtain ⟨A',real',sub',size'⟩ := fill real loss (le_trans gap (Nat.sub_le_sub_left (Nat.le_of_succ_le hi) n)) matchC bud
      exact ⟨A',C,real',sub',size'.trans (cap i le hi),hC⟩
  obtain ⟨A,B,real,_,loss,low⟩ := inductionH h hj le_rfl
  obtain ⟨a,ha,hb⟩ := finalBudget B low
  exact finish_from_budget real gap ha loss hb

end
end TreeAudit.Chain

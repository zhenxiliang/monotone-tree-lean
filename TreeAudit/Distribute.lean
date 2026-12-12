import TreeAudit.Route

/-! Exact row rescaling on the retained parents. -/
namespace TreeAudit.Route
open Finset Assemble Incidence Chain
noncomputable section
open scoped Classical

variable {n t : ℕ} {s : Rule} {H : Cube n → ℝ}
  {F G : Family n}

def retained (s : Rule) (H : Cube n → ℝ) (t : ℕ) (F G : Family n) : Finset ↥F :=
  (marked F G).filter fun A => 2 ≤ rowTotal s H (n-t) G A.val

def alloc (s : Rule) (H : Cube n → ℝ) (t : ℕ) (G : Family n) (A S : Cube n) :=
  clipped s H (n-t) G A S * (2 / rowTotal s H (n-t) G A)

abbrev rowLabel (a : ↥(retained s H t F G)) : Cube n := a.val.val

theorem retained_info (a : ↥(retained s H t F G)) :
    rowLabel a ∈ G ∧ 2 ≤ rowTotal s H (n-t) G (rowLabel a) :=
  let h := mem_filter.mp a.property
  ⟨(mem_filter.mp h.1).2,h.2⟩

theorem rowLabel_inj :
    Function.Injective (rowLabel (s:=s) (H:=H) (t:=t) (F:=F) (G:=G)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem clip_zero {A S : Cube n} (h : S ∉ upper A) (g : ℕ) :
    clipped s H g G A S = 0 := by
  simp [clipped,raw,prob,weight,h]

theorem alloc_support {A S : Cube n} (pos : 0 < alloc s H t G A S) : S ∈ upper A := by
  by_contra h
  simp [alloc,clip_zero h] at pos

theorem alloc_total {A : Cube n} (ok : 2 ≤ rowTotal s H (n-t) G A) :
    ∑ S, alloc s H t G A S = 2 := by
  unfold alloc
  rw [← sum_mul, ← sum_subset (subset_univ (upper A))
    (f:=clipped s H (n-t) G A) (fun S _ h => clip_zero h _)]
  exact mul_div_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) ok))

namespace Kernel
variable (K : Kernel s H t) (layer : ∀ A ∈ G, A.card=t)
include K layer

theorem alloc_bounds (a : ↥(retained s H t F G)) (S : Cube n) :
    0 ≤ alloc s H t G (rowLabel a) S ∧
    alloc s H t G (rowLabel a) S ≤ clipped s H (n-t) G (rowLabel a) S := by
  obtain ⟨hG,hr⟩ := retained_info a
  have h := (K.clip_bounds layer (layer _ hG) S).1
  have pos : 0 < rowTotal s H (n-t) G (rowLabel a) := by linarith
  exact ⟨mul_nonneg h (div_nonneg (by norm_num) pos.le),
    mul_le_of_le_one_right h ((div_le_one pos).mpr hr)⟩

theorem alloc_le (a : ↥(retained s H t F G)) (S : Cube n) :
    alloc s H t G (rowLabel a) S ≤ raw s H (n-t) (rowLabel a) S :=
  (K.alloc_bounds layer a S).2.trans (K.clip_bounds layer (layer _ (retained_info a).1) S).2

theorem feasible (F : Family n) :
    Rounding.Feasible (fun (a : ↥(retained s H t F G)) S => alloc s H t G (rowLabel a) S) := by
  refine ⟨fun a S => (K.alloc_bounds layer a S).1, fun a => alloc_total (retained_info a).2, ?_⟩
  intro S
  let good := retained s H t F G
  let f := fun A => clipped s H (n-t) G A S
  have sub : (univ : Finset ↥good).image rowLabel ⊆ G :=
    image_subset_iff.mpr (fun a _ => (retained_info a).1)
  apply le_trans _ (K.clip_col layer S)
  refine le_trans (b := ∑ a : ↥good, f (rowLabel a))
    (sum_le_sum (fun a _ => (K.alloc_bounds layer a S).2)) ?_
  rw [← sum_image (f:=f) rowLabel_inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg sub (fun A hA _ => (K.clip_bounds layer (layer A hA) S).1)

theorem short {A : Cube n} (hA : A.card=t)
    (hfail : rowTotal s H (n-t) G A < 2) (hlast : s.slack < (s.last:ℝ)) :
    ∃ T ⊆ upper A, ⌊s.slack⌋₊+1 ≤ T.card ∧ T.card ≤ s.last ∧
      s.demand (n-t) T.card < (∑ S ∈ T, load H G S) / (T.card:ℝ) := by
  obtain ⟨T,sub,hlo,hi,_,mean⟩ := Clipping.row_witness (upper A) (load H G)
    (prob H (n-t) A) (s.limit_pos (Nat.sub_pos_of_lt K.lt)) s.slack_nn s.slack_lt hlast
    (fun S _ => K.load_nn layer S) (fun S _ => K.prob_bounds hA S) (K.normalized A hA) hfail
  exact ⟨T,sub,hlo,hi,mean⟩

end Kernel
end
end TreeAudit.Route

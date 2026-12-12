import TreeAudit.Repair
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A5, matching on the positive support of an integral column vector. -/
namespace TreeAudit.Assign
open Finset
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J] {x : I → J → ℝ}

noncomputable def nb (x : I → J → ℝ) (i : I) : Finset J :=
  univ.filter (fun j => 0 < x i j)

theorem support_hall (nonneg : ∀ i j, 0 ≤ x i j)
    (rows : ∀ i, (∑ j, x i j)=2) (cap : ∀ j, (∑ i,x i j) ≤ 1) (S : Finset I) :
    2*S.card ≤ (S.biUnion (nb x)).card := by
  let N := S.biUnion (nb x)
  have hrow (i : I) (hi : i ∈ S) : (∑ j ∈ N, x i j) = 2 := by
    rw [← rows i]
    apply sum_subset (subset_univ N)
    intro j _ hj
    by_contra h
    exact hj (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
        ⟨mem_univ _,lt_of_le_of_ne (nonneg i j) (Ne.symm h)⟩⟩)
  have hcol (j : J) : (∑ i ∈ S, x i j) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => nonneg i j)).trans (cap j)
  have he : ((2:ℕ):ℝ)*S.card ≤ (N.card : ℝ) := by
    calc
      _ = ∑ i ∈ S, (2:ℝ) := by simp [mul_comm]
      _ = ∑ i ∈ S, ∑ j ∈ N, x i j := (sum_congr rfl hrow).symm
      _ = ∑ j ∈ N, ∑ i ∈ S, x i j := sum_comm
      _ ≤ ∑ _j ∈ N, (1:ℝ) := sum_le_sum (fun j _ => hcol j)
      _ = _ := by simp
  exact_mod_cast he

theorem assign (nonneg : ∀ i j, 0 ≤ x i j)
    (rows : ∀ i, (∑ j, x i j)=2) (cap : ∀ j, (∑ i,x i j) ≤ 1)
    (hint : ∀ j, (∑ i,x i j) = 0 ∨ (∑ i,x i j) = 1) :
    ∃ f : I × Bool → J, Function.Injective f ∧ (∀ p, 0 < x p.1 (f p)) ∧
      (∀ j, j ∈ Set.range f ↔ (∑ i, x i j) = 1) := by
  obtain ⟨f,hf,ok⟩ := Repair.hall_two (nb x) (support_hall nonneg rows cap)
  have pos (p : I × Bool) : 0 < x p.1 (f p) := (mem_filter.mp (ok p)).2
  let T : Finset J := univ.filter fun j => (∑ i, x i j) = 1
  have sub : univ.image f ⊆ T := by
    intro j hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    have hh := (pos p).trans_le (single_le_sum (f:=fun i => x i (f p))
      (fun i _ => nonneg i (f p)) (mem_univ p.1))
    exact mem_filter.mpr ⟨mem_univ _,(hint (f p)).resolve_left (ne_of_gt hh)⟩
  have eq : univ.image f = T := by
    apply eq_of_subset_of_card_le sub
    have counts : (T.card : ℝ) = (univ.image f).card := by
      calc
        _ = ∑ _ ∈ T, (1:ℝ) := by simp
        _ = ∑ j ∈ T, ∑ i, x i j := sum_congr rfl fun j hj => (mem_filter.mp hj).2.symm
        _ = ∑ j, ∑ i, x i j := by
          apply sum_subset (subset_univ T)
          exact fun j hj h => (hint j).resolve_right fun k => h (mem_filter.mpr ⟨hj,k⟩)
        _ = ∑ i, ∑ j, x i j := sum_comm
        _ = ∑ _i : I, (2:ℝ) := sum_congr rfl (fun i _ => rows i)
        _ = _ := by rw [card_image_of_injective _ hf];simp [Fintype.card_prod]
    exact_mod_cast counts.le
  refine ⟨f,hf,pos,?_⟩
  intro j
  have hj : j ∈ univ.image f ↔ j ∈ T := by rw [eq]
  simpa [T,Set.mem_range] using hj
end TreeAudit.Assign

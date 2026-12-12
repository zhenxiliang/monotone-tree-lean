import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A4. A finite nonnegative mixture of subgroup indicators gives at
    most half its mass to each nonzero fibre of an additive map. -/
namespace TreeAudit.Half
open Finset
open scoped Classical

variable {G H I J : Type*} [AddGroup G] [Fintype G] [AddGroup H]

/-- Inject the nonzero fibre into the disjoint zero fibre by translation. -/
theorem fibre_card (K : AddSubgroup G) (L : G →+ H) (y : H) (hy : y ≠ 0) :
    2 * ((univ.filter (fun u => L u = y)).filter (fun u => u ∈ K)).card ≤
      (univ.filter (fun u => u ∈ K)).card := by
  let A := (univ.filter (fun u => L u = y)).filter (fun u => u ∈ K)
  let B := univ.filter (fun u => u ∈ K)
  change 2 * A.card ≤ B.card
  by_cases h : A.Nonempty
  · obtain ⟨a,ha⟩ := h
    have fibre (u : G) (hu : u ∈ A) : L u = y ∧ u ∈ K :=
      ⟨(mem_filter.mp (mem_filter.mp hu).1).2, (mem_filter.mp hu).2⟩
    let Z := A.image (fun u => u-a)
    have hd : Disjoint A Z := by
      refine disjoint_left.mpr ?_
      intro u hu hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      have hh := (fibre _ hu).1
      rw [map_sub, (fibre _ hv).1, (fibre _ ha).1, sub_self] at hh
      exact hy hh.symm
    have sub : A ∪ Z ⊆ B := by
      intro u hu
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hu with ha' | hz
      · exact (fibre _ ha').2
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
        exact K.sub_mem (fibre _ hv).2 (fibre _ ha).2
    have hc : Z.card = A.card := card_image_of_injective A sub_left_injective
    have hb := card_le_card sub
    rwa [card_union_of_disjoint hd,hc,← two_mul] at hb
  · have hz : A = ∅ := not_nonempty_iff_eq_empty.mp h
    simp [hz]

/-- Linear prefix codes over F₂ are a special case. The finite mixture need
    not be normalized. A real weight can encode the probability of an entire
    marking pattern, after integrating out the auxiliary random variable. -/
theorem weighted_half (s : Finset I) (K : I → AddSubgroup G) (w : I → ℝ)
    (f : G → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ u, f u = ∑ i ∈ s, if u ∈ K i then w i else 0)
    (L : G →+ H) (y : H) (hy : y ≠ 0) :
    (∑ u ∈ univ.filter (fun u => L u = y), f u) ≤ (∑ u, f u)/2 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  simp only [hf]
  rw [sum_comm, sum_comm (s := univ) (t := s), sum_mul]
  refine sum_le_sum (fun i hi => ?_)
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h : 2 * (↑(((univ.filter (fun u => L u = y)).filter (fun u => u ∈ K i)).card) : ℝ)
      ≤ (↑((univ.filter (fun u => u ∈ K i)).card) : ℝ) := by
    exact_mod_cast fibre_card (K i) L y hy
  rw [mul_comm _ (2:ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (hw i hi)

omit [AddGroup G] in
/-- Count coordinate incidences under the weighted measure. No assumption of
    independence of the hits is needed. -/
theorem weighted_hits (S : Finset J) (hits : J → G → Prop) (f : G → ℝ)
    (hf : ∀ i ∈ S, (∑ u ∈ univ.filter (hits i), f u) ≤ (∑ u, f u) / 2) :
    (∑ u, f u * ((S.filter (fun i => hits i u)).card : ℝ)) ≤
      (S.card : ℝ) * ((∑ u, f u) / 2) := by
  have point (u : G) : f u * ((S.filter (fun i => hits i u)).card : ℝ) =
      ∑ i ∈ S, if hits i u then f u else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  simp only [point]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ S, (∑ u, f u)/2 :=
      sum_le_sum (fun i hi => by rw [← sum_filter]; exact hf i hi)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

omit [AddGroup G] in
/-- For s > 0, the factor on a path with b hits may be replaced by the
    endpoint chord 1+(ξ-1)b/s. Its weighted mean is at most (1+ξ)/2. -/
theorem midpoint (S : Finset J) (hs : S.Nonempty) (hits : J → G → Prop)
    (f f' : G → ℝ) (ξ : ℝ) (hξ : 1 ≤ ξ)
    (hf : ∀ i ∈ S, (∑ u ∈ univ.filter (hits i), f u) ≤ (∑ u, f u) / 2)
    (hcond : ∀ u, f' u ≤
      f u * (1 + (ξ-1)*((S.filter (fun i => hits i u)).card:ℝ)/S.card)) :
    (∑ u, f' u) ≤ (1+ξ)/2 * ∑ u, f u := by
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  let c := (ξ-1)/(S.card : ℝ)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hξ) hp.le
  let b (u : G) : ℝ := (S.filter (fun i => hits i u)).card
  have hhit : ∑ u, f u * b u ≤ (S.card : ℝ) * ((∑ u, f u)/2) :=
    weighted_hits S hits f hf
  calc
    _ ≤ ∑ u, (f u + c * (f u * b u)) := by
      refine sum_le_sum (fun u _ => (hcond u).trans (le_of_eq ?_))
      unfold c b
      ring
    _ = (∑ u, f u) + c*(∑ u, f u * b u) := by rw [sum_add_distrib,mul_sum]
    _ ≤ (∑ u, f u) + c*((S.card:ℝ)*((∑ u, f u)/2)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hhit hc) _
    _ = _ := by unfold c; field_simp; ring

/-- End-to-end weighted midpoint inequality with possibly different target
    groups for different coordinates. -/
theorem linear_midpoint (s : Finset I) (K : I → AddSubgroup G) (w : I → ℝ)
    (f : G → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ u, f u = ∑ i ∈ s, if u ∈ K i then w i else 0)
    (S : Finset J) (hs : S.Nonempty) {V : J → Type*} [∀ i, AddGroup (V i)]
    (L : ∀ i, G →+ V i) (y : ∀ i, V i) (hy : ∀ i ∈ S, y i ≠ 0)
    (f' : G → ℝ) (ξ : ℝ) (hξ : 1 ≤ ξ)
    (hcond : ∀ u, f' u ≤
      f u * (1 + (ξ-1)*((S.filter (fun i => L i u = y i)).card:ℝ)/S.card)) :
    (∑ u, f' u) ≤ (1+ξ)/2 * ∑ u, f u :=
  midpoint S hs (fun i u => L i u = y i) f f' ξ hξ
    (fun i hi => weighted_half s K w f hw hf (L i) (y i) (hy i hi)) hcond

end TreeAudit.Half

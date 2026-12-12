import TreeAudit.Candidate
import TreeAudit.LowerShadow
import TreeAudit.ShadowBridge
import TreeAudit.Repair

/-! A7-A9. The aggregate potential bound is sufficient for an actual matching.
All inequalities on the integer candidate x have the direction used in the
certificate checks. There is no assumption of a matching or a shadow bound. -/
namespace TreeAudit.Hall
open Finset Incidence ShadowBridge Candidate
open scoped FinsetFamily
noncomputable section

variable {n t : ℕ} {F U G : Finset (Cube n)}

def allow (leaf : Bool) (A : Cube n) : Finset (Cube n) :=
  if leaf then strictUpper A else upper A

theorem obstruction (leaf : Bool) (layer : ∀ A ∈ U, A.card = t)
    (gap : 2 ≤ n-t) (size : U.card ≤ 2^t)
    (bad : (U.biUnion (allow leaf)).card < 2*U.card) :
    ∃ x, Eligible n t leaf x ∧ cutoff leaf x (n-t) < (U.card : ℝ) ∧
      ratio leaf x (n-t)*((columns U).card : ℝ)/2 < (U.card : ℝ) := by
  obtain ⟨A,hA⟩ := card_pos.mp (show 0 < U.card by omega)
  have pos : 0 < (columns U).card := by
    have h := card_le_card (subset_biUnion_of_mem upper hA)
    rw [card_upper, layer A hA] at h
    exact lt_of_lt_of_le (by omega) h
  have sized := complement_sized layer
  have bound : (columns U).card ≤ n.choose (n-t-1) := by
    rw [← card_shadow_complement]
    simpa only [Fintype.card_fin] using Set.Sized.card_le sized.shadow
  obtain ⟨x,hg,hx,hl,hr⟩ := bracket gap (Nat.sub_le _ _) pos bound
  have hs : (∂ Uᶜˢ).card ≤ x.choose (n-t-1) := by rwa [card_shadow_complement]
  have heq : (fun a b : Fin n => (inferInstanceAs (LinearOrder (Fin n))).toDecidableEq a b) =
      instDecidableEqFin n := Subsingleton.elim _ _
  have shadowLaw := LowerShadow.main sized gap hg hx
  rw [heq] at shadowLaw
  obtain ⟨h1,h2⟩ := shadowLaw hs
  rw [card_complement, card_shadow_complement] at h1
  refine ⟨x,from_counts leaf gap hg hx pos hl size bad h1 ?_⟩
  cases leaf
  · exact Nat.le_refl _
  · rw [card_shadow_complement,← strictUpper_card layer] at h2
    exact h2

/-- Quantifying over all admissible indices is equivalent to bounding
the sum by the minimum over these indices when the set is nonempty. -/
def Budget (n t e : ℕ) (G : Finset (Cube n)) (a : ℝ) (leaf : Bool) : Prop :=
  ∀ x, Eligible n t leaf x →
    (e:ℝ) + 1 ≤ cutoff leaf x (n-t) ∧
    (∑ C ∈ (univ : Cube n).powersetCard t, (1+a)^(near G C).card) <
      value (n-t) e a leaf x

theorem hall_of_budget {a : ℝ} {e : ℕ} {leaf : Bool}
    (gap : 2 ≤ n-t) (layer : ∀ A ∈ F, A.card = t)
    (size : F.card ≤ 2^t) (loss : (F \ G).card ≤ e)
    (ha : 0 < a) (budget : Budget n t e G a leaf)
    (U : Finset (Cube n)) (hu : U ⊆ F) :
    2*U.card ≤ (U.biUnion (allow leaf)).card := by
  by_contra! bad
  have lay : ∀ A ∈ U, A.card = t := fun A h => layer A (hu h)
  obtain ⟨x,hx,hl,hr⟩ := obstruction leaf lay gap ((card_le_card hu).trans size) bad
  obtain ⟨hlo,hmax⟩ := budget x hx
  have hloss : (U \ G).card ≤ e := (card_le_card
    (sdiff_subset_sdiff hu (Subset.refl G))).trans loss
  have he := Nat.cast_nonneg (α:=ℝ) e
  let val := value (n-t) e a leaf x
  have h := hallPotential lay (by omega) hloss {val} (singleton_nonempty val)
    ha (by linarith : 0 < cutoff leaf x (n-t)) (by linarith) hl.le hr.le
    (mem_singleton_self _)
  rw [min'_singleton] at h
  exact (not_lt_of_ge h) hmax

theorem hall_on_subtype {a : ℝ} {e : ℕ} {leaf : Bool}
    (gap : 2 ≤ n-t) (layer : ∀ A ∈ F, A.card = t)
    (size : F.card ≤ 2^t) (loss : (F \ G).card ≤ e)
    (ha : 0 < a) (budget : Budget n t e G a leaf) :
    ∀ S : Finset (↥F), 2*S.card ≤ (S.biUnion fun x => allow leaf x.val).card := by
  intro S
  have H := hall_of_budget gap layer size loss ha budget (S.image Subtype.val)
      (image_subset_iff.mpr (fun x _ => x.property))
  have equal : (S.image Subtype.val).biUnion (allow leaf) =
      S.biUnion (fun x => allow leaf x.val) := by
    ext A
    simp
  rwa [card_image_of_injective _ Subtype.val_injective, equal] at H

theorem matching {a : ℝ} {e : ℕ} {leaf : Bool}
    (gap : 2 ≤ n-t) (layer : ∀ A ∈ F, A.card = t)
    (size : F.card ≤ 2^t) (loss : (F \ G).card ≤ e)
    (ha : 0 < a) (budget : Budget n t e G a leaf) :
    ∃ f : (↥F × Bool) → Cube n, Function.Injective f ∧
        ∀ p, f p ∈ allow leaf p.1.val := by
  exact Repair.hall_two (fun x : ↥F => allow leaf x.val)
    (hall_on_subtype gap layer size loss ha budget)

end
end TreeAudit.Hall

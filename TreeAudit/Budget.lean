import TreeAudit.Initial

/-! Collapse entrywise products into a scalar budget indexed just by the
layer and the number of monitored columns. -/
namespace TreeAudit.Route
open Finset Assemble Incidence Potential
noncomputable section
open scoped Classical

variable {n t l : ℕ} {p : Plan n} {H : Cube n → ℝ}

theorem local_index {b : Tag n} (hb : b ∈ localTags n t l) :
    b.due=t ∧ b.length=l := by
  rw [localTags] at hb
  split at hb
  · obtain ⟨C,hC,rfl⟩ := mem_image.mp hb
    exact ⟨mem_level.mp hC,by simp_all [Tag.length]⟩
  split at hb
  · obtain ⟨S,hS,rfl⟩ := mem_image.mp hb
    simp_all only [mem_level,Tag.due,Tag.length,Nat.add_sub_cancel,and_self]
  · obtain ⟨C,hC,hb⟩ := mem_biUnion.mp hb
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hb
    exact ⟨mem_level.mp hC,(mem_powersetCard.mp hT).2⟩

theorem local_mem {b : Tag n} (ht : t ∈ Icc p.start p.stop) (hl : l ∈ lengths p t)
    (hb : b ∈ localTags n t l) : b ∈ targets p :=
  mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨l,hl,hb⟩⟩

def population (n t l : ℕ) : ℕ :=
  if l=0 then n.choose t else if l=1 then n.choose (t+1)
  else n.choose t * (n-t).choose l

theorem sum_targets (p : Plan n) (a : Tag n → ℝ) :
    (∑ b ∈ targets p, a b) = ∑ t ∈ Icc p.start p.stop,
      ∑ l ∈ lengths p t, ∑ b ∈ localTags n t l, a b := by
  unfold targets
  rw [sum_biUnion]
  · refine sum_congr rfl fun t _ => sum_biUnion ?_
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hx hy =>
      h ((local_index hx).2.symm.trans (local_index hy).2)
  · intro i _ j _ h
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨_,_,hj⟩ := mem_biUnion.mp hy
    exact h ((local_index hi).1.symm.trans (local_index hj).1)

namespace Fees
variable (f : Fees p)

/-- The linear contribution of the first extension step to the log of
the initial product. No estimate on the penultimate layer is used here. -/
def first (H : Cube n → ℝ) (b : Tag n) (A : Cube n) :=
  ∑ S ∈ upper A, raw (p.rule p.start) H (n-p.start) A S * f.V H (p.start+1) b S

def sumBudget (R : ℕ → ℕ → ℝ) :=
  ∑ t ∈ Icc p.start p.stop, ∑ l ∈ lengths p t,
    (population n t l : ℝ) * (Real.exp (R t l) / f.divisor t l)

variable (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)
include kern

theorem exp_first {b : Tag n} (hb : b ∈ targets p) (ht : p.start < b.due)
    {B : Family n} (base : Realized n p.start B) :
    f.Q H p.start B b ≤ Real.exp (∑ A ∈ B, f.first H b A) / f.D b := by
  apply div_le_div_of_nonneg_right _ (f.pos_D hb).le
  rw [Real.exp_sum]
  have K := kern _ le_rfl (ht.trans_le (valid_tag hb).2.1)
  refine prod_le_prod (fun A _ => add_nonneg zero_le_one
    (f.V_nonneg kern hb _ le_rfl ht.le A)) ?_
  intro A hA
  have ha := (realized_info base).1 A hA
  rw [f.step ht ha,first,Real.exp_sum]
  apply prod_le_prod
  · intro S _
    have hW := (K.prob_bounds ha S).1
    exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (p.rule p.start).amp_pos.le) hW)
      (f.V_nonneg kern hb _ (by omega) ht S))
  · exact fun S _ => by rw [add_comm];exact Real.add_one_le_exp _

/-- Summation lemma for both the refined first-step estimate and the
coarser early/late recurrences. -/
theorem embed_of_budget (B : Family n) (base : Realized n p.start B)
    (R : ℕ → ℕ → ℝ)
    (pointwise : ∀ b ∈ targets p,
      f.Q H p.start B b ≤ Real.exp (R b.due b.length) / f.D b)
    (budget : f.sumBudget R < 1) : Embeds (p.stop+1) n := by
  apply f.embed_of_total kern B base
  have alive_all : alive (targets p) Tag.due p.start = targets p :=
    filter_eq_self.mpr fun b hb => (valid_tag hb).1
  rw [total,alive_all,sum_targets]
  refine lt_of_le_of_lt (sum_le_sum (fun t ht => sum_le_sum (fun l hl => ?_))) budget
  let z := Real.exp (R t l) / f.divisor t l
  have pos := f.positive t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 l hl
  have bound (b : Tag n) (hb : b ∈ localTags n t l) :
      f.Q H p.start B b ≤ z := by
    have hi := local_index hb
    simpa only [D,hi.1,hi.2,z] using pointwise b (local_mem ht hl hb)
  refine (sum_le_card_nsmul _ _ _ bound).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cardinal_tags n t l))
    (div_nonneg (Real.exp_pos _).le pos.le)

/-- The refined variant used by the smallest non-constructive instances. -/
theorem embed_of_first (B : Family n) (base : Realized n p.start B)
    (beginning : ∀ b ∈ targets p, p.start < b.due)
    (R : ℕ → ℕ → ℝ)
    (charges : ∀ b ∈ targets p, ∑ A ∈ B, f.first H b A ≤ R b.due b.length)
    (budget : f.sumBudget R < 1) : Embeds (p.stop+1) n := by
  apply f.embed_of_budget kern B base R _ budget
  intro b hb
  exact (f.exp_first kern hb (beginning b hb) base).trans
    (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (charges b hb)) (f.pos_D hb).le)
end Fees
end
end TreeAudit.Route

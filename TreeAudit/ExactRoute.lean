import TreeAudit.Fees

/-!
Exact, untruncated future products, defined even off the support of a prefix.
Only the product on the actual prefix has to be estimated. -/
namespace TreeAudit.Route
open Finset Assemble Incidence Chain Reduction Potential Candidate
noncomputable section
open scoped Classical

variable {n t : ℕ} {p : Plan n} {H : Cube n → ℝ} {F G : Family n}

theorem one_product {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod (f:=fun _ => (1:ℝ)) (fun i _ => zero_le_one) hf

theorem product_subset {ι : Type*} [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ}
    (h : s ⊆ t) (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have low := one_product (s:=t \ s) (f:=f) (fun i hi => hf _ (mem_sdiff.mp hi).1)
  have pos := one_product (s:=s) (f:=f) (fun i hi => hf _ (h hi))
  rw [← prod_sdiff h]
  exact le_mul_of_one_le_left (zero_le_one.trans pos) low

namespace Tag

theorem nonneg {b : Tag n} (hb : b ∈ targets p)
    (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)
    {A : Cube n} (hA : A.card=b.due) : 0 ≤ b.signal H A := by
  obtain ⟨lo,hi,ok⟩ := valid_tag hb
  cases b with
  | single S => simp [signal];split <;> norm_num
  | hall C => simp [signal];split <;> norm_num
  | group C T => exact ((kern _ lo ok.1).group_bounds hA ok.2.2.2.2).1

end Tag

namespace Fees
variable (f : Fees p)

def off (H : Cube n → ℝ) (b : Tag n) (A : Cube n) : ℝ :=
  match b with
  | .hall C => f.U (.hall C) * (Tag.hall C).signal H A
  | _ => 0

/-- The row recurrence runs backwards. If a wrong-size label is queried, its
contribution is set to zero except in the final count to avoid any support conditions on global states. -/
def backward (H : Cube n → ℝ) (b : Tag n) : ℕ → Cube n → ℝ
  | 0, A => if A.card=b.due then f.U b*b.signal H A else f.off H b A
  | v+1,A =>
    let i := b.due-(v+1)
    if A.card=i then
      (∏ S ∈ upper A, (1 + raw (p.rule i) H (n-i) A S * backward H b v S)) - 1
    else 0

def V (H : Cube n → ℝ) (i : ℕ) (b : Tag n) : Cube n → ℝ :=
  f.backward H b (b.due-i)

def Q (H : Cube n → ℝ) : Signal n (Tag n) :=
  fun i G b => (∏ A ∈ G, (1+f.V H i b A)) / f.D b

theorem atEnd {i : ℕ} {b : Tag n} (he : b.due=i)
    (layer : ∀ A ∈ G, A.card=i) : f.Q H i G b = f.expiring H G b := by
  unfold Q expiring
  congr 1
  apply prod_congr rfl
  intro A ha
  rw [V,he,Nat.sub_self,backward,layer _ ha,he,if_pos rfl]

theorem step {i : ℕ} {b : Tag n} (h : i < b.due) {A : Cube n} (ha : A.card=i) :
    1 + f.V H i b A = ∏ S ∈ upper A, (1 + raw (p.rule i) H (n-i) A S * f.V H (i+1) b S) := by
  have e : b.due-i=b.due-(i+1)+1 := by omega
  unfold V
  rw [e,backward,show b.due-(b.due-(i+1)+1)=i by omega,if_pos ha]
  ring

theorem row_full {i : ℕ} {b : Tag n} (h : i < b.due) {A : Cube n} (ha : A.card=i) :
    ∏ S, (1 + raw (p.rule i) H (n-i) A S * f.V H (i+1) b S) = 1 + f.V H i b A := by
  rw [f.step h ha]
  symm
  apply prod_subset (subset_univ _)
  intro S _ hn
  simp [raw,prob,weight,hn]

theorem V_nonneg
    (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)
    {b : Tag n} (hb : b ∈ targets p)
    (i : ℕ) (hi : p.start ≤ i) (hit : i ≤ b.due) (A : Cube n) :
    0 ≤ f.V H i b A := by
  induction hit using Nat.decreasingInduction generalizing A with
  | self =>
    rw [V,Nat.sub_self,backward]
    split
    · rename_i e
      exact mul_nonneg (f.pos_U hb).le (Tag.nonneg hb kern e)
    · cases b with
      | hall C =>
        rw [off]
        apply mul_nonneg (f.pos_U hb).le
        simp [Tag.signal]; split <;> norm_num
      | single _ | group _ _ => exact le_rfl
  | of_succ i lt ih =>
    by_cases ha : A.card=i
    · apply nonneg_of_le_add_right (a:=1)
      rw [f.step lt ha]
      apply one_product
      intro S _
      have k := kern i hi (lt.trans_le (valid_tag hb).2.1)
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (p.rule i).amp_pos.le)
        (k.prob_bounds ha S).1) (ih (by omega) S))
    · have e : b.due-i=b.due-(i+1)+1 := by omega
      rw [V,e,backward,show b.due-(b.due-(i+1)+1)=i by omega,if_neg ha]

theorem Q_nonneg
    (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)
    (i : ℕ) (hi : p.start ≤ i) (G : Family n) (b : Tag n)
    (hb : b ∈ alive (targets p) Tag.due i) : 0 ≤ f.Q H i G b := by
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  apply div_nonneg _ (f.pos_D hb).le
  exact prod_nonneg fun A _ => add_nonneg zero_le_one (f.V_nonneg kern hb i hi he A)

theorem hall_value (G : Family n)
    (C : Cube n) (hc : C ∈ level n t) :
    f.Q H t G (Tag.hall C) = (1+f.moment t 0)^(near G C).card / f.divisor t 0 := by
  have eq : (Tag.hall C).due=t := mem_level.mp hc
  have atHall (A : Cube n) : f.V H t (Tag.hall C) A =
      f.moment t 0 * (Tag.hall C).signal H A := by
    simp only [V,eq,Nat.sub_self,backward,off,U,Tag.length,ite_self]
  unfold Q D
  simp only [eq,Tag.length,atHall]
  congr 1
  rw [← prod_const]
  unfold near
  rw [prod_filter]
  refine prod_congr rfl ?_
  intro A _
  rw [Tag.signal]
  split <;> simp

end Fees
end
end TreeAudit.Route

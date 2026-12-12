import TreeAudit.Path

/-! A10-A12. The exact backward product is bounded by the endpoint sum
whenever each endpoint's two scalar comparisons hold. This proof never
uses a bound on a whole row as if it were valid for each endpoint. -/
namespace TreeAudit.Route
open Finset Assemble Incidence Branch
open PrefixBridge (Reachable)
noncomputable section
open scoped Classical

variable {n i : ℕ} {H : Cube n → ℝ} {B : Family n} {A X : Cube n}
    {p : Plan n} {f : Fees p} {b : Tag n}

abbrev kBound (b : Tag n) (i : ℕ) (A : Cube n) :=
  Tag.childrenLimit (b.due-i) (Tag.width n b.due b.length) (b.inside A)
abbrev nBound (b : Tag n) (i : ℕ) (A : Cube n) :=
  Tag.endsLimit (b.due-i) (Tag.width n b.due b.length) (b.inside A)

structure Control (p : Plan n) (f : Fees p) (H : Cube n → ℝ) (B : Family n) (b : Tag n) where
  W : ℕ → Cube n → Cube n → ℝ
  x : ℕ → Cube n → Cube n → ℝ
  terminal : ∀ A, A ∈ b.ends A → W b.due A A = f.U b
  pos : ∀ i, p.start ≤ i → i < b.due → ∀ A, A.card=i → Reachable B A →
      ∀ X ∈ b.ends A, 0 ≤ x i A X
  average : ∀ i, p.start ≤ i → i < b.due → ∀ A, A.card=i → Reachable B A →
      ∀ X ∈ b.ends A, (∑ y ∈ X \ A, W (i+1) (insert y A) X) ≤ ((b.due-i:ℕ):ℝ) * x i A X
  update : ∀ i, p.start < i → i < b.due → ∀ A, A.card=i → Reachable B A →
      ∀ X ∈ b.ends A,
        psi (kBound b i A) (x i A X) ((nBound b i A:ℝ) * path p H b A X) ≤ W i A X

theorem path_nonneg (hb : b ∈ targets p)
    (pos : ∀ Y, Y.card ≤ p.stop → 0 < H Y)
    (hx : X ∈ b.ends A) : 0 ≤ path p H b A X := by
  have he := (b.roof_size hb hx).trans_le (Tag.height_le hb)
  have sub := Subset.trans (Tag.mem_ends.mp hx).2.1 (b.roof_extends X)
  exact mul_nonneg (scale_nn p _ _)
    (div_nonneg (pos _ he).le (pos _ ((card_le_card sub).trans he)).le)

namespace Control
variable (c : Control p f H B b)

theorem terminal_eq (hb : b ∈ targets p)
    (pos : ∀ Y, Y.card ≤ p.stop → 0 < H Y) (ha : A.card=b.due) :
    f.V H b.due b A = spread p H b (c.W b.due) A := by
  rw [Fees.V,Nat.sub_self,Fees.backward,if_pos ha,
      Tag.signal_formula H hb ha (pos A (ha.trans_le (valid_tag hb).2.1))]
  have unique (X) (hx : X ∈ b.ends A) : A=X := by
    obtain ⟨hc,sub,_⟩ := Tag.mem_ends.mp hx
    exact eq_of_subset_of_card_le sub (hc.trans ha.symm).le
  rw [spread]
  split
  · rename_i h
    rw [sum_eq_single_of_mem A h (fun X hx ne => False.elim (ne (unique X hx).symm)),c.terminal A h]
    simp [path,ha,scale,mul_comm]
  · rename_i h
    rw [show b.ends A = ∅ by
      exact eq_empty_iff_forall_not_mem.mpr fun X hx => h ((unique X hx).symm ▸ hx)]
    simp

theorem expand (hb : b ∈ targets p)
    (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)
    (pos : ∀ Y, Y.card ≤ p.stop → 0 < H Y)
    (lo : p.start ≤ i) (hi : i < b.due) (ha : A.card=i) (hr : Reachable B A)
    (ih : ∀ S ∈ upper A, f.V H (i+1) b S ≤ spread p H b (c.W (i+1)) S) :
    ∑ S ∈ upper A, raw (p.rule i) H (n-i) A S * f.V H (i+1) b S ≤
        spread p H b (c.x i) A := by
  have K := kern i lo (hi.trans_le (valid_tag hb).2.1)
  have hpos (S) (hS : S ∈ upper A) : 0 < H S := by
    apply pos
    rw [(mem_upper.mp hS).2,ha]
    exact hi.trans_le (valid_tag hb).2.1
  have hn : b.due ≤ n := (valid_tag hb).2.1.trans (by have := p.space;omega)
  refine le_trans (sum_le_sum (fun S hS => mul_le_mul_of_nonneg_left (ih S hS)
    (show 0 ≤ raw (p.rule i) H (n-i) A S from mul_nonneg (mul_nonneg
      (by norm_num) (p.rule i).amp_pos.le) (K.prob_bounds ha S).1))) ?_
  rw [split_first p H b _ ha hi hn hpos]
  apply sum_le_sum
  intro X hx
  have hp : 0 < ((b.due-i:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  refine (mul_le_mul_of_nonneg_left (c.average _ lo hi _ ha hr X hx)
    (div_nonneg (path_nonneg hb pos hx) hp.le)).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']

theorem exact_bound (hb : b ∈ targets p)
    (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)
    (pos : ∀ Y, Y.card ≤ p.stop → 0 < H Y)
    (lo : p.start < i) (hi : i ≤ b.due) (ha : A.card=i) (hr : Reachable B A) :
    f.V H i b A ≤ spread p H b (c.W i) A := by
  induction hi using Nat.decreasingInduction generalizing A with
  | self => exact (c.terminal_eq hb pos ha).le
  | of_succ i lt ih =>
    have nextBound (S) (hs : S ∈ upper A) :
        f.V H (i+1) b S ≤ spread p H b (c.W (i+1)) S := by
      obtain ⟨sub,sz⟩ := mem_upper.mp hs
      exact ih (by omega) (by omega) (by
        obtain ⟨P,hP,hpa⟩ := hr;exact ⟨P,hP,Subset.trans hpa sub⟩)
    have linear := c.expand hb kern pos lo.le lt ha hr nextBound
    let w := fun S => raw (p.rule i) H (n-i) A S * f.V H (i+1) b S
    have wp (S) (_ : S ∈ upper A) : 0 ≤ w S :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (p.rule i).amp_pos.le)
        ((kern i lo.le (lt.trans_le (valid_tag hb).2.1)).prob_bounds ha S).1)
        (f.V_nonneg kern hb (i+1) (by omega) lt S)
    let sel := (b.starts A).image (fun y => insert y A)
    have incl : sel ⊆ upper A := image_mono (fun y => insert y A) (b.starts_out A)
    have zero (S) (hs : S ∈ upper A) (no : S ∉ sel) : w S=0 := by
      have hn := nextBound S hs
      have hp := wp S hs
      have hrw : 0 ≤ raw (p.rule i) H (n-i) A S := mul_nonneg
        (mul_nonneg (by norm_num) (p.rule i).amp_pos.le)
        ((kern i lo.le (lt.trans_le (valid_tag hb).2.1)).prob_bounds ha S).1
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
      have nh : y ∉ b.starts A := fun h => no (mem_image_of_mem _ h)
      rw [spread,b.no_child A (mem_compl.mp hy) nh,sum_empty] at hn
      exact le_antisymm (mul_nonpos_of_nonneg_of_nonpos hrw hn) hp
    have counts := Tag.counts hb (ha.trans_le lt.le)
    rw [ha] at counts
    have kp : 0 < kBound b i A := by unfold kBound Tag.childrenLimit;split <;> omega
    have small : sel.card ≤ kBound b i A := card_image_le.trans counts.2
    have pf : ∏ S ∈ sel, (1+w S) = ∏ S ∈ upper A, (1+w S) :=
      prod_subset incl (fun S h e => by simp [zero S h e])
    have sf : ∑ S ∈ sel, w S = ∑ S ∈ upper A, w S := sum_subset incl zero
    have est := padded sel w kp small (fun S h => wp S (incl h))
    rw [pf,sf] at est
    apply le_of_add_le_add_left (a:=(1:ℝ))
    rw [f.step lt ha]
    apply est.trans
    have nonneg := sum_nonneg wp
    refine (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg nonneg (Nat.cast_nonneg _)))
        (add_le_add_left (div_le_div_of_nonneg_right linear (Nat.cast_nonneg _)) _) _).trans ?_
    refine psi_sum (b.ends A) _ (path p H b A) (c.x i A) (c.W i A)
      (fun _ h => path_nonneg hb pos h) (c.pos _ lo.le lt _ ha hr) ?_
    intro X hX
    have hq : 0 ≤ path p H b A X := path_nonneg hb pos hX
    exact (psi_mono _ (c.pos _ lo.le lt _ ha hr _ hX) (mul_nonneg (by positivity) hq)
      le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr counts.1) hq)).trans
      (c.update _ lo lt _ ha hr X hX)

theorem start_bound (hb : b ∈ targets p)
    (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)
    (pos : ∀ Y, Y.card ≤ p.stop → 0 < H Y)
    (hi : p.start < b.due) (ha : A.card=p.start) (hr : Reachable B A) :
    f.first H b A ≤ spread p H b (c.x p.start) A := by
  apply c.expand hb kern pos le_rfl hi ha hr
  intro S hS
  obtain ⟨sub,hs⟩ := mem_upper.mp hS
  exact c.exact_bound hb kern pos (by omega) hi (by omega) (by
    obtain ⟨P,hP,hpa⟩ := hr;exact ⟨P,hP,Subset.trans hpa sub⟩)

end Control
end
end TreeAudit.Route

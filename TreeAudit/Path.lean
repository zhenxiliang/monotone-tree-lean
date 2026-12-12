import TreeAudit.Support
import TreeAudit.PrefixStep

/-! Path splitting for an arbitrary monitored target and arbitrary terminal
endpoint coefficients. The kernel is not uniform, but fixing the final set
makes the contributions from its possible first steps exactly equal. -/
namespace TreeAudit.Route
open Finset Assemble Incidence Branch
noncomputable section
open scoped Classical

theorem padded {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    {k : ℕ} (kp : 0 < k) (ck : s.card ≤ k) (hp : ∀ i ∈ s, 0 ≤ p i) :
    ∏ i ∈ s, (1+p i) ≤ (1+(∑ i ∈ s, p i)/k)^k := by
  let t := s.disjSum (range (k-s.card))
  have eq : t.card=k := by rw [card_disjSum,card_range,Nat.add_sub_of_le ck]
  let p' : ι ⊕ ℕ → ℝ := Sum.elim p (fun _ => 0)
  have nn : ∀ i ∈ t, 0 ≤ p' i := by
    intro i hi
    rcases mem_disjSum.mp hi with ⟨x,hx,rfl⟩ | ⟨y,_,rfl⟩
    · exact hp x hx
    · exact le_rfl
  have ht := row_amgm t (card_pos.mp (eq.symm ▸ kp)) p' nn
  rw [eq] at ht
  simpa only [t,prod_disj_sum,sum_disj_sum,p',Sum.elim_inl,Sum.elim_inr,add_zero,
    prod_const_one,mul_one,sum_const_zero] using ht

theorem psi_sum {ι : Type*} (s : Finset ι) (k : ℕ) (q x w : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hw : ∀ i ∈ s, psi k (x i) (s.card*q i) ≤ w i) :
    (1+(∑ i ∈ s, q i*x i)/k)^k ≤ 1 + ∑ i ∈ s, q i*w i := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  rw [add_comm 1 (∑ i ∈ s, q i*w i), ← sub_le_iff_le_add]
  exact (row_jensen s h k q x hq hx).trans
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hw i hi) (hq i hi))

variable {n i t v : ℕ} {H : Cube n → ℝ} {B : Family n} {A S X : Cube n}
    {p : Plan n} {b : Tag n}

def scale (p : Plan n) (i v : ℕ) : ℝ :=
  (∏ k ∈ range v, 2 * (p.rule (i+k)).amp) / (n-i).choose v

theorem scale_nn (p : Plan n) (i v : ℕ) : 0 ≤ scale p i v :=
  div_nonneg (prod_nonneg fun k _ => mul_nonneg (by norm_num) (p.rule _).amp_pos.le)
    (Nat.cast_nonneg _)

theorem scale_step (p : Plan n) (i v : ℕ) (h : i+v+1 ≤ n) :
    2*(p.rule i).amp/((n-i:ℕ):ℝ) * scale p (i+1) v =
      scale p i (v+1)/((v+1:ℕ):ℝ) := by
  have e : ((n-i:ℕ):ℝ) * ((n-(i+1)).choose v:ℝ) =
      ((n-i).choose (v+1):ℝ) * ((v+1:ℕ):ℝ) := by
    exact_mod_cast (show (n-i)*(n-(i+1)).choose v = (n-i).choose (v+1)*(v+1) from by
      have aux := Nat.succ_mul_choose_eq (n-(i+1)) v
      rwa [show (n-(i+1)).succ=n-i by omega] at aux)
  unfold scale
  rw [prod_range_succ',div_mul_div_comm,div_div,e]
  simp only [Nat.add_zero,Nat.add_succ,Nat.succ_add,Nat.add_assoc]
  rw [mul_comm]

def path (p : Plan n) (H : Cube n → ℝ) (b : Tag n) (A X : Cube n) : ℝ :=
  scale p A.card (b.due-A.card) * (H (b.roof X) / H A)

theorem path_step (p : Plan n) (H : Cube n → ℝ) (b : Tag n)
    (ha : A.card=i) (hi : i < b.due) (hn : b.due ≤ n)
    (hs : S ∈ upper A) (pos : 0 < H S) (X : Cube n) :
    raw (p.rule i) H (n-i) A S * path p H b S X =
      path p H b A X / ((b.due-i:ℕ):ℝ) := by
  have eq : S.card=i+1 := (mem_upper.mp hs).2.trans (congrArg Nat.succ ha)
  let v := b.due-(i+1)
  have hv : b.due-i=v+1 := by omega
  have hstep := scale_step p i v (by omega)
  rw [raw,prob,weight,if_pos hs,path,path,ha,eq,hv]
  change 2*(p.rule i).amp*(H S / H A / _) * (scale p (i+1) v * _) = _
  calc
    _ = (2*(p.rule i).amp/((n-i:ℕ):ℝ) * scale p (i+1) v) *
          (H (b.roof X)/H A) * (H S / H S) := by ring
    _ = _ := by rw [hstep,div_self pos.ne'];ring

namespace Tag

theorem child_ends (b : Tag n) (y : Fin n) (hy : y ∉ A) :
    b.ends (insert y A) = (b.ends A).filter (fun X => y ∈ X \ A) := by
  ext X
  simp only [mem_filter,mem_ends,insert_subset_iff,mem_sdiff]
  tauto

theorem starts_out (b : Tag n) (A : Cube n) : b.starts A ⊆ Aᶜ := by
  intro y hy
  obtain ⟨X,_,h⟩ := mem_biUnion.mp hy
  exact mem_compl.mpr (mem_sdiff.mp h).2

theorem no_child (b : Tag n) (A : Cube n) {y : Fin n} (h : y ∉ A) (nh : y ∉ b.starts A) :
    b.ends (insert y A) = ∅ := by
  rw [child_ends b _ h,eq_empty_iff_forall_not_mem]
  intro X hx
  exact nh (mem_starts (mem_filter.mp hx).1 y (mem_filter.mp hx).2)
end Tag

def spread (p : Plan n) (H : Cube n → ℝ) (b : Tag n) (W : Cube n → Cube n → ℝ) (A : Cube n) :=
  ∑ X ∈ b.ends A, path p H b A X * W A X

theorem split_first (p : Plan n) (H : Cube n → ℝ) (b : Tag n)
    (W : Cube n → Cube n → ℝ) (ha : A.card=i) (hi : i < b.due) (hn : b.due ≤ n)
    (pos : ∀ S ∈ upper A, 0 < H S) :
    ∑ S ∈ upper A, raw (p.rule i) H (n-i) A S * spread p H b W S =
      ∑ X ∈ b.ends A, path p H b A X / ((b.due-i:ℕ):ℝ) *
        ∑ y ∈ X \ A, W (insert y A) X := by
  calc
    _ = ∑ y ∈ Aᶜ, ∑ X ∈ b.ends A, if y ∈ X \ A then
        path p H b A X / ((b.due-i:ℕ):ℝ) * W (insert y A) X else 0 := by
      rw [upper,sum_image (upper_inj A)]
      apply sum_congr rfl
      intro y hy
      have hs : insert y A ∈ upper A := mem_image_of_mem _ hy
      rw [spread,b.child_ends y (mem_compl.mp hy),mul_sum,sum_filter]
      refine sum_congr rfl ?_
      intro X _
      rw [← mul_assoc,path_step p H b ha hi hn hs (pos _ hs)]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro X _
      have eq : Aᶜ.filter (fun y => y ∈ X \ A) = X \ A := by
        ext y
        exact mem_filter.trans ⟨And.right,
          fun h => ⟨mem_compl.mpr (mem_sdiff.mp h).2,h⟩⟩
      rw [← sum_filter,eq,mul_sum]

end
end TreeAudit.Route

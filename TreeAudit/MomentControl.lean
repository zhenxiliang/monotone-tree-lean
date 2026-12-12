import TreeAudit.MomentRoute

/-! The two-endpoint propagation with a variable upper endpoint coefficient. -/
namespace TreeAudit.Moment
open Finset Route Branch Assemble Incidence
open PrefixBridge (Reachable)
open scoped Classical
noncomputable section
variable {n i : ℕ} {H : Cube n → ℝ} {B : Family n} {A X : Cube n}
    {p : Plan n} {f : Fees p} {b : Tag n} {v : Cube n → ℝ}

structure Control (p : Plan n) (f : Fees p) (H : Cube n → ℝ) (B : Family n) (b : Tag n) (v : Cube n → ℝ) where
  W : ℕ → Cube n → Cube n → ℝ
  x : ℕ → Cube n → Cube n → ℝ
  terminal : ∀ A, A ∈ b.ends A → W b.due A A = v (b.roof A)
  above : ∀ A, A ∈ b.ends A → amplitude f H b A ≤ v (b.roof A)
  pos : ∀ i, p.start ≤ i → i < b.due → ∀ A, A.card=i → Reachable B A →
      ∀ X ∈ b.ends A, 0 ≤ x i A X
  average : ∀ i, p.start ≤ i → i < b.due → ∀ A, A.card=i → Reachable B A →
      ∀ X ∈ b.ends A, (∑ y ∈ X \ A, W (i+1) (insert y A) X) ≤ ((b.due-i:ℕ):ℝ) * x i A X
  update : ∀ i, p.start < i → i < b.due → ∀ A, A.card=i → Reachable B A →
      ∀ X ∈ b.ends A,
        psi (kBound b i A) (x i A X) ((nBound b i A:ℝ) * path p H b A X) ≤ W i A X

namespace Control
variable (c : Control p f H B b v)

theorem terminal_le (hb : b ∈ targets p)
    (pos : ∀ Y, Y.card ≤ p.stop → 0 < H Y) (ha : A.card=b.due) :
    V f H b.due b A ≤ spread p H b (c.W b.due) A := by
  rw [V,Nat.sub_self,backward,if_pos ha,
      Tag.signal_formula H hb ha (pos A (ha.trans_le (valid_tag hb).2.1))]
  have unique (X) (hx : X ∈ b.ends A) : A=X := by
    obtain ⟨hc,sub,_⟩ := Tag.mem_ends.mp hx
    exact eq_of_subset_of_card_le sub (hc.trans ha.symm).le
  rw [spread]
  split
  · rename_i h
    rw [sum_eq_single_of_mem A h (fun X hx ne => False.elim (ne (unique X hx).symm)),c.terminal A h]
    have hratio : 0 ≤ H (b.roof A)/H A := div_nonneg
      (pos _ ((b.roof_size hb h).trans_le (Tag.height_le hb))).le
      (pos A (ha.trans_le (valid_tag hb).2.1)).le
    simp only [path,ha,Nat.sub_self,scale]
    simpa [scale,mul_comm] using mul_le_mul_of_nonneg_right (c.above A h) hratio
  · rename_i h
    rw [show b.ends A = ∅ by
      exact eq_empty_iff_forall_not_mem.mpr fun X hx => h ((unique X hx).symm ▸ hx)]
    simp

theorem expand (hb : b ∈ targets p)
    (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)
    (pos : ∀ Y, Y.card ≤ p.stop → 0 < H Y)
    (lo : p.start ≤ i) (hi : i < b.due) (ha : A.card=i) (hr : Reachable B A)
    (ih : ∀ S ∈ upper A, V f H (i+1) b S ≤ spread p H b (c.W (i+1)) S) :
    ∑ S ∈ upper A, raw (p.rule i) H (n-i) A S * V f H (i+1) b S ≤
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
    V f H i b A ≤ spread p H b (c.W i) A := by
  induction hi using Nat.decreasingInduction generalizing A with
  | self => exact (c.terminal_le hb pos ha)
  | of_succ i lt ih =>
    have nextBound (S) (hs : S ∈ upper A) :
        V f H (i+1) b S ≤ spread p H b (c.W (i+1)) S := by
      obtain ⟨sub,sz⟩ := mem_upper.mp hs
      exact ih (by omega) (by omega) (by
        obtain ⟨P,hP,hpa⟩ := hr;exact ⟨P,hP,Subset.trans hpa sub⟩)
    have linear := c.expand hb kern pos lo.le lt ha hr nextBound
    let w := fun S => raw (p.rule i) H (n-i) A S * V f H (i+1) b S
    have wp (S) (_ : S ∈ upper A) : 0 ≤ w S :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (p.rule i).amp_pos.le)
        ((kern i lo.le (lt.trans_le (valid_tag hb).2.1)).prob_bounds ha S).1)
        (V_nonneg f kern hb (i+1) (by omega) lt S)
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
    rw [step f lt ha]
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
    first f H b A ≤ spread p H b (c.x p.start) A := by
  apply c.expand hb kern pos le_rfl hi ha hr
  intro S hS
  obtain ⟨sub,hs⟩ := mem_upper.mp hS
  exact c.exact_bound hb kern pos (by omega) hi (by omega) (by
    obtain ⟨P,hP,hpa⟩ := hr;exact ⟨P,hP,Subset.trans hpa sub⟩)

theorem sum_keys (hb : b ∈ targets p) (ha : A.card=p.start)
    (hpos : ∀ X, X.card ≤ p.stop → 0 < H X)
    (K : Cube n → ℝ)
    (hk : ∀ E ∈ b.keys, 0 ≤ K E)
    (bound : ∀ X ∈ b.ends A, c.x p.start A X ≤ K (b.roof X)) :
    spread p H b (c.x p.start) A ≤
      ∑ E ∈ b.keys, if A ⊆ E then
        (reuse p.start b.due b.length:ℝ) * scale p p.start (b.due-p.start) *
        (H E/H A*K E) else 0 := by
  unfold spread
  rw [← sum_fiberwise_of_maps_to (g:=b.roof) (t:=b.keys)
    (fun _ h => b.key_mem hb h)]
  apply sum_le_sum
  intro E he
  split
  · rename_i hsub
    let m := scale p p.start (b.due-p.start) * (H E/H A*K E)
    have nn : 0 ≤ m := mul_nonneg (scale_nn p _ _) (mul_nonneg
      (div_nonneg (hpos E ((Tag.key_size hb he).trans_le (Tag.height_le hb))).le
        (hpos A (ha.trans_le p.ord)).le) (hk E he))
    have bnd (X) (hx : X ∈ (b.ends A).filter (fun X => b.roof X=E)) :
        path p H b A X * c.x p.start A X ≤ m := by
      obtain ⟨hX,eq⟩ := mem_filter.mp hx
      apply (mul_le_mul_of_nonneg_left (bound X hX) (path_nonneg hb hpos hX)).trans
      exact le_of_eq (by simp only [m,path,ha,eq,mul_assoc])
    apply (sum_le_card_nsmul _ _ m bnd).trans
    rw [nsmul_eq_mul,mul_assoc (reuse _ _ _ : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Tag.fiber_count hb ha he hsub)) nn
  · rename_i no
    have empty : (b.ends A).filter (fun X => b.roof X=E) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro X hx
      obtain ⟨hX,eq⟩ := mem_filter.mp hx
      exact no (Subset.trans (Tag.mem_ends.mp hX).2.1 (eq ▸ b.roof_extends X))
    rw [empty,sum_empty]

theorem initial (hb : b ∈ targets p) (ht : p.start < b.due)
    (kern : ∀ i, p.start ≤ i → i < p.stop → Kernel (p.rule i) H i)
    (hpos : ∀ X, X.card ≤ p.stop → 0 < H X)
    (base : Realized n p.start B)
    {R₀ P : ℝ} (nn : 0 ≤ R₀ * P)
    (K : Cube n → ℝ) (hk : ∀ E ∈ b.keys, 0 ≤ K E)
    (bound : ∀ A ∈ B, ∀ X ∈ b.ends A, c.x p.start A X ≤ K (b.roof X))
    (pay : ∀ E ∈ b.keys, ∑ A ∈ B.filter (fun A => A ⊆ E), H E/H A * K E ≤ R₀*P) :
    (∑ A ∈ B, first f H b A) ≤ initialRate p R₀ P b.due b.length := by
  have ha := (realized_info base).1
  have estim := sum_le_sum (s:=B) (fun A h =>
    (c.start_bound hb kern hpos ht (ha A h) ⟨A,h,Subset.rfl⟩).trans
      (c.sum_keys hb (ha A h) hpos K hk (bound A h)))
  rw [sum_comm] at estim
  apply estim.trans
  let m := (reuse p.start b.due b.length:ℝ) * scale p p.start (b.due-p.start)
  have mn : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) (scale_nn _ _ _)
  have aux (E) (he : E ∈ b.keys) :
      (∑ A ∈ B, if A ⊆ E then m * (H E/H A*K E) else 0) ≤ m*(R₀*P) := by
    rw [← sum_filter,← mul_sum]
    exact mul_le_mul_of_nonneg_left (pay _ he) mn
  apply (sum_le_card_nsmul _ _ _ aux).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Tag.key_count hb)) (mul_nonneg mn nn)).trans
  exact le_of_eq (by unfold initialRate m;ring)

end Control

open Refined (Data Line classOf)
variable {a : Data p} {h₀ : ℝ}

def control (m : Tau.Mesh a b.due b.length)
    (hb : b ∈ targets p) (sel : a.Selected B h₀)
    (high : ∀ A, A ∈ b.ends A → amplitude f (a.kernel B) b A ≤ m.u (m.pick B (b.roof A))) :
    Control p f (a.kernel B) B b (fun E => m.u (m.pick B E)) where
  W i A X := Tau.Strip.eval i A (m.selected B (b.roof X)).val a B b
  x i A X := Tau.Strip.eval i A (m.selected B (b.roof X)).arg a B b
  terminal A ha := by
    have no := (Tag.mem_ends.mp ha).2.2.1
    let d := m.selected B (b.roof A)
    change Tau.Strip.eval _ _ d.val _ _ _ = _
    rw [Tau.Strip.eval,show classOf b A=false by simp [classOf,no],Line.eval,
      d.last.1,d.last.2,mix]
    ring
  above := high
  pos i _ hi A hA hr _ _ := by
    have ha := hA.trans_le (hi.le.trans (valid_tag hb).2.1)
    obtain ⟨h₁,h₂⟩ := a.in_unit sel hr ha
    exact Line.eval_ns _ h₁ h₂
  average i lo hi A hA hr X hx := (m.selected B (b.roof X)).average hb sel lo hi hA hr hx
  update i lo hi A hA hr X hx := by
    have he := (b.roof_size hb hx).trans_le (Tag.height_le hb)
    have x := m.pick_spec (B:=B) he
    exact (m.selected B (b.roof X)).advance hb sel lo hi hA hr hx x.2.1 x.2.2.1

theorem first_bound (m : Tau.Mesh a b.due b.length)
    (hb : b ∈ targets p) (sel : a.Selected B h₀) (ht : p.start < b.due)
    (high : ∀ A, A ∈ b.ends A → amplitude f (a.kernel B) b A ≤ m.u (m.pick B (b.roof A)))
    {R₀ P : ℝ} (hR : a.M*a.δ+a.bound ≤ R₀) (pn : 0 ≤ P)
    (pay : ∀ k, ((m.bin k).high - (m.bin k).left) * (m.bin k).first ≤ P) :
    (∑ A ∈ B, first f (a.kernel B) b A) ≤ initialRate p R₀ P b.due b.length := by
  have nn : 0 ≤ R₀ := le_trans (add_nonneg (mul_nonneg a.hm.le a.hd.le) a.hb) hR
  apply (control m hb sel high).initial hb ht (a.valid B) (a.pos B) sel.realized (mul_nonneg nn pn)
    (fun E => (m.selected B E).first)
  · exact fun _ _ => Tau.Strip.first_nn _
  · exact fun A ha X _ => (m.selected B (b.roof X)).start hb sel ha
  · intro E he
    have h := (Tag.key_size hb he).trans_le (Tag.height_le hb)
    obtain ⟨lower,_,_,upper⟩ := m.pick_spec (B:=B) h
    exact Tau.initial_charge sel h lower upper (Tau.Strip.first_nn _) hR (pay _)

end
end TreeAudit.Moment

import TreeAudit.Envelope

/-! Initial aggregation by the column for a group and by the terminal label
otherwise. The coefficient on each key can depend on the endpoint bin. -/
namespace TreeAudit.Route
open Finset Assemble Incidence
noncomputable section
open scoped Classical
variable {n : ℕ} {p : Plan n} {b : Tag n} {A E : Cube n} {H : Cube n → ℝ}
  {B : Family n} {f : Fees p}

def keyCount (n t l : ℕ) :=
  if l=0 then (n-t)*t else if l=1 then t+1 else l

def reuse (j t l : ℕ) := if 2 ≤ l then t-j+1 else 1

namespace Tag

def keys (b : Tag n) := if b.grouped then b.walls else b.ends ∅

theorem many_iff (hb : b ∈ targets p) : b.grouped ↔ 2 ≤ b.length := by
  cases b with
  | group => exact iff_of_true trivial (valid_tag hb).2.2.2.1
  | single | hall => simp [grouped,length]

theorem key_mem (b : Tag n) (hb : b ∈ targets p) {X : Cube n} (hx : X ∈ b.ends A) :
    b.roof X ∈ b.keys := by
  rw [keys]
  split
  · exact b.roof_wall hb (by assumption) hx
  · rename_i no
    rw [roof,if_neg no]
    obtain ⟨hc,_,h1,h2⟩ := mem_ends.mp hx
    exact mem_ends.mpr ⟨hc,empty_subset _,h1,h2⟩

theorem key_size (hb : b ∈ targets p) (he : E ∈ b.keys) : E.card=b.height := by
  rw [keys] at he
  split at he
  · rename_i yes
    simpa only [height,if_pos yes] using wall_size hb he
  · rename_i no
    simpa only [height,if_neg no,Nat.add_zero] using (mem_ends.mp he).1

theorem key_count (hb : b ∈ targets p) : b.keys.card ≤ keyCount n b.due b.length := by
  rw [keys]
  split
  · rename_i yes
    have hl := (many_iff hb).mp yes
    rw [wall_count hb,width,keyCount,if_neg (by omega : b.length≠0),if_neg (by omega : b.length≠0),
      if_neg (by omega : b.length≠1)]
  · rename_i no
    have h := total_open hb no
    have hl := mt (many_iff hb).mpr no
    by_cases hz : b.length=0
    · simpa [keyCount,hz] using h
    · simpa [keyCount,show b.length=1 by omega] using h

theorem fiber_count (hb : b ∈ targets p) (ha : A.card=p.start) (he : E ∈ b.keys)
    (hsub : A ⊆ E) :
    ((b.ends A).filter (fun X => b.roof X=E)).card ≤ reuse p.start b.due b.length := by
  rw [reuse]
  split
  · rename_i h
    have hg := (many_iff hb).mpr h
    rw [keys,if_pos hg] at he
    rw [← ha]
    exact roof_fiber hb hg he hsub (ha.trans_le (valid_tag hb).1)
  · rename_i h
    have no := mt (many_iff hb).mp h
    apply card_le_one.mpr
    intro X hx Y hy
    simpa only [roof,if_neg no] using (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

end Tag

def initialRate (p : Plan n) (R₀ P : ℝ) (t l : ℕ) : ℝ :=
  (keyCount n t l:ℝ) * (reuse p.start t l:ℝ) * scale p p.start (t-p.start) * (R₀*P)

namespace Control

variable (c : Control p f H B b)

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
    (∑ A ∈ B, f.first H b A) ≤ initialRate p R₀ P b.due b.length := by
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
end
end TreeAudit.Route

import TreeAudit.Affine

/-! Realization of an affine strip on the actual family of initial labels.
Nothing in this file requires uniform estimates at unreachable starting sets. -/
namespace TreeAudit.Refined
open Route Branch Assemble Finset
open PrefixBridge (Reachable)
noncomputable section
open scoped Classical

variable {n i : ℕ} {p : Plan n} {a : Data p} {B : Family n}
         {A X : Cube n} {h₀ U : ℝ} {b : Tag n}

theorem mass_bound (hb : b ∈ targets p) (sel : a.Selected B h₀)
    (hA : A.card=i) (hr : Reachable B A) (hx : X ∈ b.ends A)
    {c : Bool} {z : ℝ} {m : Line} (hz : a.δ * a.kernel B (b.roof X) ≤ z)
    (d : weightBound a b.due b.length i c z m) :
    (N n b.due b.length i c:ℝ) * path p (a.kernel B) b A X ≤ m.eval (a.norm B A) := by
  have hE := (b.roof_size hb hx).trans_le (Tag.height_le hb)
  have sub := Subset.trans (Tag.mem_ends.mp hx).2.1 (b.roof_extends X)
  have ha := (card_le_card sub).trans hE
  obtain ⟨u0,u1⟩ := a.in_unit sel hr ha
  have mp : 0 ≤ mass p b.due b.length i c := mul_nonneg (by positivity) (scale_nn _ _ _)
  rw [path,hA,← mul_assoc]
  change mass p b.due b.length i c * _ ≤ _
  rcases d with fixed|⟨lo,hi⟩
  · have h := PrefixBridge.direct B a.ell a.hd a.hm (Data.stop_lt p) sub hE
    rw [b.roof_size hb hx,rank_eq hb,hA] at h
    apply (mul_le_mul_of_nonneg_left h mp).trans
    refine fixed.trans ?_
    unfold Line.eval mix
    nlinarith only [mul_nonneg u0 (sub_nonneg.mpr m.mono)]
  · have h := PrefixBridge.ratio_bound sel a.hd a.hm a.admissible hr ha
      (Data.stop_lt p).le hE hz
    rw [hA] at h
    apply (mul_le_mul_of_nonneg_left h mp).trans
    apply le_trans _ (PrefixBridge.mix_le u0 u1 lo hi)
    change _ * (z * (1+a.D i * a.norm B A)) ≤ _
    exact le_of_eq (by unfold mix;ring)

namespace Strip
variable (d : Strip a b.due b.length U)

def eval (i : ℕ) (A : Cube n) (D : ℕ → Bool → Line) (a : Data p) (B : Family n)
    (b : Tag n) : ℝ :=
  (D i (classOf b A)).eval (a.norm B A)

theorem average (hb : b ∈ targets p) (sel : a.Selected B h₀)
    (lo : p.start ≤ i) (hi : i < b.due) (hA : A.card=i)
    (hr : Reachable B A) (hx : X ∈ b.ends A) :
    ∑ y ∈ X \ A, eval (i+1) (insert y A) d.val a B b ≤
      ((b.due-i:ℕ):ℝ) * eval i A d.arg a B b := by
  have hc := (Tag.mem_ends.mp hx).1
  have xs := (Tag.mem_ends.mp hx).2.1
  have hv : X.card - A.card = b.due-i := by rw [hc,hA]
  have vp : 0 < b.due-i := Nat.sub_pos_of_lt hi
  have xh := hc.trans_le (valid_tag hb).2.1
  by_cases h : b.inside A
  · obtain ⟨m,ac⟩ := Tag.inside_iff.mp h
    have hfc := Tag.outside_one hb m hx
    have ne : b.length ≠ 1 := (class_used hb A).resolve_left
      (by simp [classOf,h])
    obtain ⟨rho,b0,b1⟩ := d.inner ne i lo hi
    rw [eval,show classOf b A=true by simp [classOf,h]]
    refine le_trans ?_ (PrefixBridge.inner_sum sel a.hd a.hm a.admissible hr xs xh
      (Data.stop_lt p).le hv vp ac hfc
      (d.val (i+1) false).mono (d.val (i+1) true).mono
      (r:=d.blend i true) (a₀:=(d.val (i+1) false).lo)
      (by rw [hA];exact rho) b0 b1)
    apply sum_le_sum
    intro y _
    have h1 : b.inside (insert y A) ↔ y ∈ b.center := by
      rw [Tag.inside_iff,insert_subset_iff]
      simp [m,ac]
    by_cases hy : y ∈ b.center
    · simp only [eval,classOf,h1,decide_eq_true hy,if_pos hy,Line.eval,Data.norm,le_refl]
    · simp only [eval,classOf,h1,decide_eq_false hy,if_neg hy,Line.eval,Data.norm,le_refl]
  · obtain ⟨rho,b0,b1⟩ := d.outer i lo hi
    rw [eval,show classOf b A=false by simp [classOf,h]]
    refine le_trans ?_ (PrefixBridge.outer_sum sel a.hd a.hm a.admissible hr xs xh
      (Data.stop_lt p).le hv vp (d.val (i+1) false).mono
      (r:=d.blend i false) (by rw [hA];exact rho) b0 b1)
    refine sum_le_sum ?_
    intro y _
    have hy : ¬ b.inside (insert y A) :=
      fun hc => h (Tag.inside_down hc (subset_insert _ _))
    simp only [eval,classOf,decide_eq_false hy,Line.eval,Data.norm,le_refl]

theorem advance (hb : b ∈ targets p) (sel : a.Selected B h₀)
    (lo : p.start < i) (hi : i < b.due) (hA : A.card=i)
    (hr : Reachable B A) (hx : X ∈ b.ends A)
    (hz : a.δ * a.kernel B (b.roof X) ≤ d.right) :
    psi (kBound b i A) (eval i A d.arg a B b)
      ((nBound b i A:ℝ)* path p (a.kernel B) b A X) ≤ eval i A d.val a B b := by
  have ha := hA.trans_le (hi.le.trans (valid_tag hb).2.1)
  obtain ⟨u0,u1⟩ := a.in_unit sel hr ha
  obtain ⟨mw,l,h⟩ := d.step i lo hi _ (class_used hb A)
  rw [← class_K,← class_N]
  exact Line.propagated _ _ _ _ u0 u1 ((d.arg i _).eval_ns u0 u1)
    (mul_nonneg (Nat.cast_nonneg _) (path_nonneg hb (a.pos B) hx)) le_rfl
    (mass_bound hb sel hA hr hx hz mw) l h

theorem first_nn : 0 ≤ d.first := by
  have h := (d.arg p.start false).nonneg.trans (d.arg p.start false).mono
  unfold first
  split
  · exact h
  · exact h.trans (le_max_left _ _)

theorem start (hb : b ∈ targets p) (sel : a.Selected B h₀)
    (ha : A ∈ B) : eval p.start A d.arg a B b ≤ d.first := by
  have hA := (realized_info sel.realized).1 A ha
  obtain ⟨u0,u1⟩ := a.in_unit sel (show Reachable B A from ⟨A,ha,Subset.rfl⟩)
    (hA.trans_le p.ord)
  refine ((d.arg p.start _).eval_le u0 u1).trans ?_
  rw [first]
  split
  · rename_i h
    rw [(class_used hb A).resolve_right (not_not.mpr h)]
  · cases classOf b A; exacts [le_max_left _ _,le_max_right _ _]

end Strip
end
end TreeAudit.Refined

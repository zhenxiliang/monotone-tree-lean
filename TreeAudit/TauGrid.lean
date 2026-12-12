import TreeAudit.TauMesh
namespace TreeAudit.Tau
open Route Branch Assemble Finset
open PrefixBridge (Reachable)
open Refined (Data Line classOf)
noncomputable section
open scoped Classical
variable {n i : ℕ} {p : Plan n} {a : Data p} {B : Family n}
         {A X : Cube n} {h₀ P : ℝ} {b : Tag n} {f : Fees p}

structure Grid (a : Data p) (t l : ℕ) (U P : ℝ) where
  mesh : Mesh a t l
  same : ∀ k, mesh.u k = U
  nn : 0 ≤ P
  pay : ∀ k, ((mesh.bin k).high - (mesh.bin k).left) * (mesh.bin k).first ≤ P

namespace Grid
variable (g : Grid a b.due b.length (f.U b) P)
def control (hb : b ∈ targets p) (sel : a.Selected B h₀) :
    Control p f (a.kernel B) B b where
  W i A X := Strip.eval i A (g.mesh.selected B (b.roof X)).val a B b
  x i A X := Strip.eval i A (g.mesh.selected B (b.roof X)).arg a B b
  terminal A ha := by
    have no := (Tag.mem_ends.mp ha).2.2.1
    let d := g.mesh.selected B (b.roof A)
    change Strip.eval _ _ d.val _ _ _ = _
    rw [Strip.eval,show classOf b A=false by simp [classOf,no],Line.eval,
      d.last.1,d.last.2,g.same,mix]
    ring
  pos i _ hi A hA hr _ _ := by
    have ha := hA.trans_le (hi.le.trans (valid_tag hb).2.1)
    obtain ⟨h₁,h₂⟩ := a.in_unit sel hr ha
    exact Line.eval_ns _ h₁ h₂
  average i lo hi A hA hr X hx := (g.mesh.selected B (b.roof X)).average hb sel lo hi hA hr hx
  update i lo hi A hA hr X hx := by
    have he := (b.roof_size hb hx).trans_le (Tag.height_le hb)
    exact (g.mesh.selected B (b.roof X)).advance hb sel lo hi hA hr hx
      (g.mesh.pick_spec (B:=B) he).2.1 (g.mesh.pick_spec (B:=B) he).2.2.1

include g in
theorem first_bound (hb : b ∈ targets p) (sel : a.Selected B h₀) (ht : p.start < b.due)
    {R₀ : ℝ} (hR : a.M*a.δ+a.bound ≤ R₀) :
    (∑ A ∈ B, f.first (a.kernel B) b A) ≤ initialRate p R₀ P b.due b.length := by
  have nn : 0 ≤ R₀ := le_trans (add_nonneg (mul_nonneg a.hm.le a.hd.le) a.hb) hR
  apply (g.control hb sel).initial hb ht (a.valid B) (a.pos B) sel.realized (mul_nonneg nn g.nn)
    (fun E => (g.mesh.selected B E).first)
  · exact fun _ _ => Strip.first_nn _
  · exact fun A ha X _ => (g.mesh.selected B (b.roof X)).start hb sel ha
  · intro E he
    have h := (Tag.key_size hb he).trans_le (Tag.height_le hb)
    obtain ⟨lower,_,_,upper⟩ := g.mesh.pick_spec (B:=B) h
    exact initial_charge sel h lower upper (Strip.first_nn _) hR (g.pay _)

end Grid

theorem refined_given (f : Fees p) (sel : a.Selected B h₀)
    (beginning : lengths p p.start = ∅) {R₀ : ℝ} (hR : a.M*a.δ+a.bound ≤ R₀)
    (P : ℕ → ℕ → ℝ)
    (grids : ∀ t ∈ Icc p.start p.stop, ∀ l ∈ lengths p t,
      Nonempty (Grid a t l (f.moment t l) (P t l)))
    (budget : f.sumBudget (fun t l => initialRate p R₀ (P t l) t l) < 1) :
    Embeds (p.stop+1) n := by
  have early (b : Tag n) (hb : b ∈ targets p) : p.start < b.due := by
    have hl := Tag.length_mem hb
    apply lt_of_le_of_ne (valid_tag hb).1
    intro he
    rw [← he,beginning] at hl
    simp at hl
  apply f.embed_of_first (a.valid B) B sel.realized early _ _ budget
  intro b hb
  obtain ⟨lo,hi,_⟩ := valid_tag hb
  obtain ⟨grid⟩ := grids _ (mem_Icc.mpr ⟨lo,hi⟩) _ (Tag.length_mem hb)
  exact Grid.first_bound (b:=b) (f:=f) grid hb sel (early b hb) hR

theorem criterion (a : Data p) (f : Fees p)
    (q : Fin p.start → ℕ) (hq : ∀ i, 0 < q i ∧ q i ≤ i.val+1)
    (hspace : ∑ i, 2^(q i) ≤ n)
    (initial : Prefix.spectral n p.stop a.ell q = a.bound)
    (beginning : lengths p p.start = ∅) {R₀ : ℝ} (hR : a.M*a.δ+a.bound ≤ R₀)
    (P : ℕ → ℕ → ℝ)
    (grids : ∀ t ∈ Icc p.start p.stop, ∀ l ∈ lengths p t,
      Nonempty (Grid a t l (f.moment t l) (P t l)))
    (budget : f.sumBudget (fun t l => initialRate p R₀ (P t l) t l) < 1) :
    Embeds (p.stop+1) n := by
  have hs := Data.stop_lt p
  obtain ⟨B,h₀,good⟩ := Prefix.exists_prefix q hq hspace (by omega) p.ord hs.le a.ell a.hd a.hm
  rw [initial] at good
  exact refined_given f (a:=a) good beginning hR P grids budget

end
end TreeAudit.Tau

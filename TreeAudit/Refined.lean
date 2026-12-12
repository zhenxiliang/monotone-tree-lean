import TreeAudit.Strips

/-! The refined embedding theorem with only scalar hypotheses. All choices
of linear maps and vertex assignments, and all inequalities involving
vertices or sets of vertices, are discharged here. -/
namespace TreeAudit.Refined
open Route Branch Assemble Finset
open PrefixBridge (Reachable)
noncomputable section
open scoped Classical

variable {n i : ℕ} {p : Plan n} {a : Data p} {B : Family n}
         {A X : Cube n} {h₀ P : ℝ} {b : Tag n} {f : Fees p}

namespace Grid
variable (g : Grid a b.due b.length (f.U b) P)

/-- Select a single strip per key, independently of the starting vertex. -/
def selected (B : Family n) (E : Cube n) : Strip a b.due b.length (f.U b) :=
  if h : E.card ≤ p.stop then
    g.bin (g.cover _ (mul_pos a.hd (a.pos B E h)) (a.z_le B E h)).choose
  else
    g.bin (g.cover 1 one_pos le_rfl).choose

theorem selected_bounds {E : Cube n} (h : E.card ≤ p.stop) :
    (g.selected B E).left ≤ a.δ * a.kernel B E ∧
    a.δ * a.kernel B E ≤ (g.selected B E).right ∧
    (1-(g.selected B E).left) * (g.selected B E).first ≤ P := by
  rw [selected,dif_pos h]
  have fact := (g.cover _ (mul_pos a.hd (a.pos B E h)) (a.z_le B E h)).choose_spec
  exact ⟨fact.1,fact.2,g.pay _⟩

def control (hb : b ∈ targets p) (sel : a.Selected B h₀) :
    Control p f (a.kernel B) B b where
  W i A X := Strip.eval i A (g.selected B (b.roof X)).val a B b
  x i A X := Strip.eval i A (g.selected B (b.roof X)).arg a B b
  terminal A ha := by
    have no := (Tag.mem_ends.mp ha).2.2.1
    let d := g.selected B (b.roof A)
    change Strip.eval _ _ d.val _ _ _ = _
    rw [Strip.eval,show classOf b A=false by simp [classOf,no],Line.eval,
      d.last.1,d.last.2,mix]
    ring
  pos i _ hi A hA hr _ _ := by
    have ha := hA.trans_le (hi.le.trans (valid_tag hb).2.1)
    obtain ⟨h₁,h₂⟩ := a.in_unit sel hr ha
    exact Line.eval_ns _ h₁ h₂
  average i lo hi A hA hr X hx := (g.selected B (b.roof X)).average hb sel lo hi hA hr hx
  update i lo hi A hA hr X hx := by
    have he := (b.roof_size hb hx).trans_le (Tag.height_le hb)
    exact (g.selected B (b.roof X)).advance hb sel lo hi hA hr hx
      (g.selected_bounds (B:=B) he).2.1

include g in
theorem first_bound (hb : b ∈ targets p) (sel : a.Selected B h₀) (ht : p.start < b.due)
    {R₀ : ℝ} (hR : a.M*a.δ+a.bound ≤ R₀) :
    (∑ A ∈ B, f.first (a.kernel B) b A) ≤ initialRate p R₀ P b.due b.length := by
  have nn : 0 ≤ R₀ := le_trans (add_nonneg (mul_nonneg a.hm.le a.hd.le) a.hb) hR
  apply (g.control hb sel).initial hb ht (a.valid B) (a.pos B) sel.realized (mul_nonneg nn g.nn)
    (fun E => (g.selected B E).first)
  · exact fun _ _ => Strip.first_nn _
  · exact fun A ha X _ => (g.selected B (b.roof X)).start hb sel ha
  · intro E he
    have h := (Tag.key_size hb he).trans_le (Tag.height_le hb)
    obtain ⟨lower,_,payment⟩ := g.selected_bounds (B:=B) h
    exact PrefixBridge.initial_charge sel a.hd a.hm (Data.stop_lt p).le h lower
      (Strip.first_nn _) hR payment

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
end TreeAudit.Refined

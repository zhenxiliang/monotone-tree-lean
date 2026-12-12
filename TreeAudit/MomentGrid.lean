import TreeAudit.MomentInterface
/-! A variable mesh coefficient dominates the contribution of a supported
column, using the minimum of the kernel and one-step exchange bounds. -/
namespace TreeAudit.Moment
open Finset Route Assemble
open Refined (Data)
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {a : Data p} {f : Fees p}
  {B : Family n} {b : Tag n} {P R₀ h₀ : ℝ}

theorem rise_mono {θ x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    rise θ x ≤ rise θ y := by
  rw [rise,div_le_iff₀ hx,mul_comm (rise θ y)]
  exact sub_le_iff_le_add'.mpr (chord (a:=θ) (hx.trans_le hxy) hx.le hxy)

theorem amount (hb : b ∈ targets p) {A : Cube n} (ha : A ∈ b.ends A)
    {w u : ℝ} (hw : w ≤ Tau.tau B p.stop a.ell a.δ a.M (b.roof A))
    (hs : Start a b.due b.length (f.U b) w u) :
    amplitude f (a.kernel B) b A ≤ u := by
  unfold Start at hs
  rw [amplitude]
  by_cases g : b.grouped
  · have many := (Tag.many_iff hb).mp g
    rw [if_pos many] at hs
    rw [if_pos g]
    have hA := (Tag.mem_ends.mp ha).1
    have hE := b.roof_size hb ha
    rw [Tag.height,if_pos g] at hE
    have he := (b.roof_size hb ha).trans_le (Tag.height_le hb)
    have ht : b.due < p.stop := hE.symm.trans_le he
    have hp := a.pos B A (hA.trans_le ht.le)
    have hsig := Tag.signal_formula (a.kernel B) hb hA hp
    rw [if_pos ha] at hsig
    have kernel := a.valid B b.due (valid_tag hb).1 ht
    have info := Tag.local_info (show b ∈ today p b.due from mem_filter.mpr ⟨hb,rfl⟩)
      kernel hA (show 0 < b.length by omega)
    have cap := info.2.2.2.2
    rw [limitWeight,if_pos many] at cap
    have ratio := Tau.compare B a.ell a.hd a.hm (b.roof_extends A) he (Data.stop_lt p)
    have cmp := ratio.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hw 1) (sub_nonneg.mpr (Tau.factor_one n a.ell A.card (b.roof A).card))))
    rw [hA,hE,Tau.factor,Nat.Ico_succ_singleton,prod_singleton,add_sub_cancel_left] at cmp
    rw [theta,limitWeight,if_pos many]
    apply le_trans _ hs
    exact rise_mono (hsig.symm ▸ div_pos (a.pos B _ he) hp)
      (le_min cap (hsig.trans_le cmp))
  · rw [if_neg g]
    rwa [if_neg (mt (Tag.many_iff hb).mpr g)] at hs

theorem Grid.first_bound (g : Grid a b.due b.length (f.U b) P)
    (hb : b ∈ targets p) (sel : a.Selected B h₀) (ht : p.start < b.due)
    (hR : a.M*a.δ+a.bound ≤ R₀) :
    (∑ A ∈ B, first f (a.kernel B) b A) ≤ initialRate p R₀ P b.due b.length := by
  apply Moment.first_bound g.mesh hb sel ht _ hR g.nn g.pay
  intro A ha
  have h := (b.roof_size hb ha).trans_le (Tag.height_le hb)
  exact amount hb ha (g.mesh.pick_spec (B:=B) h).2.2.1 (g.start _)

end
end TreeAudit.Moment

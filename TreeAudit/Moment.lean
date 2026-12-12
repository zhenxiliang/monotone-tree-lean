import TreeAudit.MomentCharge

/-! A complete analytic criterion for the variant in moment-note.md.
Its only inputs are prefix, scalar, and strip inequalities. -/
namespace TreeAudit.Moment
open Finset Route Assemble Potential
open Refined (Data)
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n} {a : Data p} {f : Fees p}
  {B : Family n} {m D h₀ R₀ μ J : ℝ}

theorem last_budget (g : Final a (f.moment p.stop 0) R₀ m D μ J)
    (sel : a.Selected B h₀) (ht : p.start < p.stop)
    (hR : a.M*a.δ + a.bound ≤ R₀) (miss : MeanMiss B p.stop m)
    {z : ℝ} (endCost : 1 + μ*J ≤ Real.exp z) :
    (∑ b ∈ localTags n p.stop 0, Q f (a.kernel B) p.start B b) ≤
      (population n p.stop 0:ℝ) * (Real.exp z / f.divisor p.stop 0) := by
  have hpos := f.positive p.stop p.ord le_rfl 0 (by simp [lengths,p.terminal])
  have eq (C) (hc : C ∈ level n p.stop) :
      Q f (a.kernel B) p.start B (Tag.hall C) ≤
        Real.exp (Final.centerRate a f B C) / f.divisor p.stop 0 := by
    obtain ⟨hb,due⟩ := mem_filter.mp (hall_today p.ord le_rfl p.terminal hc)
    have h := exp_first f (a.valid B) hb (ht.trans_eq due.symm) sel.realized
    rw [Fees.D,due,Tag.length] at h
    exact h
  rw [localTags,if_pos rfl,population,if_pos rfl,sum_image (by
    intro x _ y _ h
    exact Tag.hall.inj h)]
  apply (sum_le_sum eq).trans
  rw [←sum_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right ((g.aggregate sel ht hR miss).trans
    (mul_le_mul_of_nonneg_left endCost (Nat.cast_nonneg _))) hpos.le

theorem regular_budget {t l : ℕ} (ht : t ∈ Ico p.start p.stop) (hl : l ∈ lengths p t)
    (sel : a.Selected B h₀) (early : p.start < t) (hR : a.M*a.δ + a.bound ≤ R₀)
    {P R : ℝ} (g : Grid a t l (f.moment t l) P) (cost : initialRate p R₀ P t l ≤ R) :
    (∑ b ∈ localTags n t l, Q f (a.kernel B) p.start B b) ≤
      (population n t l:ℝ) * (Real.exp R / f.divisor t l) := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp ht
  have pos := f.positive t lo hi.le l hl
  have bound (b : Tag n) (hb : b ∈ localTags n t l) :
      Q f (a.kernel B) p.start B b ≤ Real.exp R / f.divisor t l := by
    obtain ⟨due,len⟩ := local_index hb
    have valid := local_mem (mem_Icc.mpr ⟨lo,hi.le⟩) hl hb
    have start := early.trans_eq due.symm
    have h := exp_first f (a.valid B) valid start sel.realized
    rw [Fees.D,due,len] at h
    apply h.trans
    apply div_le_div_of_nonneg_right _ pos.le
    apply Real.exp_le_exp.mpr
    apply le_trans _ cost
    have use := fun (k : Grid a b.due b.length (f.U b) P) =>
      k.first_bound valid sel start hR
    rw [Fees.U,due,len] at use
    exact use g
  refine (sum_le_card_nsmul _ _ _ bound).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cardinal_tags n t l))
    (div_nonneg (Real.exp_pos _).le pos.le)

theorem criterion (a : Data p) (f : Fees p)
    (q : Fin p.start → ℕ) (hq : ∀ i, 0 < q i ∧ q i ≤ i.val+1)
    (hspace : ∑ i, 2^(q i) ≤ n)
    (initial : Prefix.spectral n p.stop a.ell q = a.bound)
    (beginning : lengths p p.start = ∅) {R₀ m D μ J : ℝ}
    (hR : a.M*a.δ+a.bound ≤ R₀) (hm : missBound q n p.stop ≤ m)
    (P R : ℕ → ℕ → ℝ)
    (grids : ∀ t ∈ Ico p.start p.stop, ∀ l ∈ lengths p t,
      Nonempty (Grid a t l (f.moment t l) (P t l)))
    (final : Nonempty (Final a (f.moment p.stop 0) R₀ m D μ J))
    (cost : ∀ t ∈ Ico p.start p.stop, ∀ l ∈ lengths p t,
      initialRate p R₀ (P t l) t l ≤ R t l)
    (endCost : 1+μ*J ≤ Real.exp (R p.stop 0))
    (budget : f.sumBudget R < 1) :
    Embeds (p.stop+1) n := by
  have hs := Data.stop_lt p
  obtain ⟨B,base,sel,miss⟩ := exists_prefix_missing q hq hspace (by omega) p.ord hs.le a.ell
    a.hd a.hm initial.le
  have miss' : MeanMiss B p.stop m := fun E he hr =>
    (miss E he hr).trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
  apply embed_of_total f (a.valid B) B sel.realized
  have alive_all : alive (targets p) Tag.due p.start = targets p :=
    filter_eq_self.mpr fun b hb => (valid_tag hb).1
  rw [total,alive_all,sum_targets]
  refine lt_of_le_of_lt (sum_le_sum (fun t ht => sum_le_sum (fun l hl => ?_))) budget
  obtain ⟨lo,hi⟩ := mem_Icc.mp ht
  have early : p.start < t := by
    refine lt_of_le_of_ne lo ?_
    intro he
    rw [←he,beginning] at hl
    simp at hl
  rcases hi.eq_or_lt with eq|lt
  · subst t
    have zl : l=0 := by simpa [lengths,p.terminal] using hl
    subst l
    obtain ⟨g⟩ := final
    exact last_budget g sel early hR miss' endCost
  · have ht' := mem_Ico.mpr ⟨lo,lt⟩
    obtain ⟨g⟩ := grids t ht' l hl
    exact regular_budget ht' hl sel early hR g (cost t ht' l hl)

end
end TreeAudit.Moment

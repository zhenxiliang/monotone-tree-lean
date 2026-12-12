import TreeAudit.CompactLongSpec
import TreeAudit.CompactLongPrefix

/-! The total initial sum over every Boolean-lattice target, for the
large-depth schedule. -/
namespace TreeAudit.CompactLongPlan
open Finset Route CompactLongShape Assemble Potential CompactPathScale
noncomputable section

variable {n d j t l B : ℕ} {h : Cube n → ℝ} {F : Family n} {h₀ : ℝ}

theorem cost_per_target {m D R c q : ℝ} (hm : 0 < m) (hd : 0 < D)
    (h₁ : q ≤ Real.exp R / D)
    (h₂ : c < Real.log D - R - Real.log m) :
    q ≤ Real.exp (-c) / m := by
  apply h₁.trans
  rw [div_le_div_iff₀ hd hm]
  have a : R+Real.log m ≤ -c + Real.log D := by linarith
  have b := Real.exp_le_exp.mpr a
  rwa [Real.exp_add,Real.exp_add,Real.exp_log hm,Real.exp_log hd] at b

theorem by_length {p : Plan n} {f : Fees p}
    (hs : Success d p f h F) (ht : t ∈ Icc p.start p.stop) (hl : l ∈ lengths p t) :
    (∑ b ∈ localTags n t l, f.Q h p.start F b) ≤ Real.exp (-saved n d t) := by
  have hb := cardinal_tags n t l
  change (localTags n t l).card ≤ population n t l at hb
  rcases (localTags n t l).eq_empty_or_nonempty with he|he
  · rw [he,sum_empty];exact (Real.exp_pos _).le
  let m := population n t l
  have pos : 0 < (m:ℝ) := Nat.cast_pos.mpr ((card_pos.mpr he).trans_le hb)
  have bd (b) (h₁ : b ∈ localTags n t l) :
      f.Q h p.start F b ≤ Real.exp (-saved n d t) / (m:ℝ) := by
    have hb' := local_mem ht hl h₁
    obtain ⟨R,hr,hlow⟩ := hs b hb'
    obtain ⟨e,u⟩ := local_index h₁
    rw [e,u] at hlow
    exact cost_per_target pos (f.pos_D hb') hr hlow
  apply (sum_le_card_nsmul _ _ _ bd).trans
  rw [nsmul_eq_mul]
  have hz := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb : ((localTags n t l).card:ℝ) ≤ m)
    (show 0 ≤ Real.exp (-saved n d t)/(m:ℝ) by positivity)
  exact hz.trans (mul_div_cancel₀ _ pos.ne').le

variable (v : Valid n d j)

theorem by_time (hs : Success d (plan v) (fees v) h F)
    (ht : t ∈ Icc (plan v).start (plan v).stop) :
    (∑ l ∈ lengths (plan v) t, ∑ b ∈ localTags n t l, (fees v).Q h (plan v).start F b) ≤
      Real.exp (-saved n d t) := by
  have bound := sum_le_card_nsmul _ _ _ (fun l hl => by_length hs ht hl)
  have size : (lengths (plan v) t).card ≤ 1 := by
    have hi : t ≤ d-1 := (mem_Icc.mp ht).2
    rcases hi.eq_or_lt with eq|lt
    · rw [eq,lengths_last,card_singleton]
    rcases lt_or_ge t (t₀ n) with e|e
    · simp [lengths_before v e]
    rw [lengths_mid v e lt,card_singleton]
  rw [nsmul_eq_mul] at bound
  exact bound.trans (mul_le_of_le_one_left (Real.exp_pos _).le (by exact_mod_cast size))

theorem summed (hs : Success d (plan v) (fees v) h F) :
    total (targets (plan v)) Tag.due ((fees v).Q h) (plan v).start F < 1 := by
  have e : alive (targets (plan v)) Tag.due (plan v).start = targets (plan v) :=
    filter_eq_self.mpr fun b hb => (valid_tag hb).1
  rw [total,e,sum_targets]
  apply lt_of_le_of_lt (sum_le_sum (fun i hi => by_time v hs hi))
  change (∑ i ∈ Icc j (d-1), Real.exp (-saved n d i)) < 1
  have hn : (900:ℝ) ≤ n := by exact_mod_cast v.size
  apply lt_of_le_of_lt _ (CompactBudgets.total hn)
  have d0 := v.large
  have dn := v.hlt
  have pre : ((Icc j (d-1)).filter (fun i => i+9≤d)).card ≤ n := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [Nat.card_Icc]; omega
  have post : ((Icc j (d-1)).filter (fun i => ¬ i+9≤d)).card ≤ 10 := by
    have sub : (Icc j (d-1)).filter (fun i => ¬ i+9≤d) ⊆ Icc (d-8) (d-1) := by
      intro i hi
      simp only [mem_filter,mem_Icc] at hi
      exact mem_Icc.mpr ⟨by omega,hi.1.2⟩
    refine (card_le_card sub).trans ?_
    rw [Nat.card_Icc];omega
  have eq (i : ℕ) : Real.exp (-saved n d i) =
      if i+9≤d then Real.exp (-(9/1000)*(n:ℝ)) else Real.exp (-(1/100)*(n:ℝ)) := by
    unfold saved;split <;> rw [neg_mul]
  simp_rw [eq]
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr pre) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast post) (Real.exp_pos _).le)

theorem conclude (data : CompactLongPrefix.Data n d j B F h h₀)
    (hs : Success d (plan v) (fees v) h F) : Embeds d n := by
  have kern : ∀ i, (plan v).start ≤ i → i < (plan v).stop → Kernel ((plan v).rule i) h i := by
    intro i lo hi
    have lt : i < d-1 := hi
    exact data.kernel i (by omega) _ (room v (by omega))
  have final := (fees v).embed_of_total kern F data.realized (summed v hs)
  change Embeds (d-1+1) n at final
  rwa [Nat.sub_add_cancel (show 1 ≤ d by have := v.large;omega)] at final

end
end TreeAudit.CompactLongPlan

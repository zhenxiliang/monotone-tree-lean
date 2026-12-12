import TreeAudit.CompactLongFees

namespace TreeAudit.CompactLongPlan
open Finset Route CompactPathScale CompactLongShape CompactAsymptotic
noncomputable section
variable {n d j t l : ℕ} (v : Valid n d j)

include v in
theorem fees_cases (hi : t ≤ d-1) (hl : l ∈ lengths (plan v) t) :
    early n d t l (moment n l) (fee n t l) ∨
    groups n d t l (moment n l) (fee n t l) ∨
    final n d t l (moment n l) (fee n t l) := by
  have hn : 0 < n := by have := v.size;omega
  have hU := moment_pos hn l
  rcases classify v hi hl with ⟨rfl,rfl⟩|⟨ht,hd,eq⟩
  · right;right
    refine ⟨rfl,rfl,by norm_num [moment],?_⟩
    have cc : 0 < (n.choose (d-1):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by have := v.hlt;omega))
    rw [fee,if_pos rfl,FlatHall.price,Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity)]
    exact le_rfl
  rcases lt_or_ge (t+8) d with pre|recent
  · left
    have hh := eq.trans (slots_early pre ht)
    subst hh
    refine ⟨pre,ht,rfl,by norm_num [moment],?_⟩
    rw [fee,if_neg (by decide : (1:ℕ)≠0), if_pos rfl, Real.log_rpow (by positivity)]
    norm_num [moment]
  right;left
  have hle : l ≤ n-t := by have := v.gap (show t≤d by omega);have := all_slots d n t;omega
  have values : (t+4 ≤ d ∧ l=3) ∨ (t+3=d ∧ l=5) ∨ (t+2=d ∧ l=12) := by
    unfold slots at eq
    split_ifs at eq <;> omega
  refine ⟨recent,by omega,ht,hle,?_,?_⟩
  · rcases values with ⟨h,hh⟩|⟨h,hh⟩|⟨h,hh⟩
    · exact Or.inl ⟨h,hh,by norm_num [hh,moment]⟩
    · exact Or.inr (Or.inl ⟨h,hh,by norm_num [hh,moment]⟩)
    · exact Or.inr (Or.inr ⟨h,hh,by norm_num [hh,moment]⟩)
  · have hh : 0 < H := by norm_num [H]
    rw [fee,if_neg (by omega : l≠0),if_neg (by omega : l≠1),Real.log_rpow (by positivity)]

theorem spec : Spec d j (plan v) (fees v) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · exact fun i h => room v (by have := mem_Ico.mp h;omega)
  · exact fun _ _ => rfl
  · intro b hb
    refine lt_of_le_of_ne (valid_tag hb).1 ?_
    intro eq
    have hm := Tag.length_mem hb
    rw [← eq,show (plan v).start=j from rfl, lengths_before v v.start] at hm
    simp at hm
  · intro b hb
    exact fees_cases v (valid_tag hb).2.1 (Tag.length_mem hb)

end
end TreeAudit.CompactLongPlan

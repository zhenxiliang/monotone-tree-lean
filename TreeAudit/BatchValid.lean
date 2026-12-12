import TreeAudit.BatchPlan
import TreeAudit.BatchCheck
import TreeAudit.LowerLogarithms

/-! Convert the discrete certificate into bounds for the plan and the
prefix. The actual counting threshold is verified on each side. -/
namespace TreeAudit.Batch.Recipe
open Finset hiding val
open SpectralFixed PsiFixed Prefix BlockBounds

noncomputable section
variable {r : Recipe} {d : ℕ}

structure Facts (r : Recipe) : Prop where
  valid : r.Valid
  fit : 2*r.j ≤ r.start
  deltaPos : 0 < r.delta
  cover : r.cover = true
  checks : ∀ t, r.T ≤ t → t ≤ r.h → r.pays t = true
  steep : 2 ≤ Real.log (1+r.gain r.T)/(2*r.H)
  narrow : ∀ i, i < r.j → 0 < r.q i ∧ r.q i ≤ i+1
  slots : ∑ i : Fin r.j, 2^(r.q i) ≤ r.n
  initial : spectral r.n r.h r.L (widths r.j r.q) ≤ r.M * ((r.D:ℝ)/1000)

private theorem log221 : (16:ℝ)/3 < Real.log 221 := by
  have h := LowerLogarithms.lower (a:=16) (b:=3) (r:=1024) (x:=221) (y:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem ready_sound (h : r.ready d = true) :
    r.h+1=d ∧ threshold d+1=r.n ∧ r.Facts := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨eq,shape⟩,qw⟩,cov⟩,br⟩,sp⟩,rows⟩ := h
  obtain ⟨sz,gap,low,fit,small,pos,del,k1,kb,fin,early,p0,hu,pp,uu,space⟩ :=
    of_decide_eq_true shape
  have hgap : 86 ≤ r.n-r.h := by unfold g at gap;omega
  have htop : r.h+1 ≤ r.n-2 := by omega
  have hn : 0<r.n := by omega
  have hs : 0 < r.start := by unfold start;omega
  have hp : 0 < r.h := by unfold T at low;omega
  have fs : r.j < r.start := by omega
  have comp (t : ℕ) (lo : r.T≤t) (hi : t≤r.h) :
      0 < r.amount t ∧ r.pays t = true := by
    have h := HallFixed.all_spec _ _ rows (r.h-t)
      (show r.h-t < 8 by unfold T at lo;omega)
    simpa only [Nat.sub_sub_self hi,Bool.and_eq_true,decide_eq_true_eq] using h
  have q0 : (0:ℝ)<r.Q := Nat.cast_pos.mpr pos
  have n0 : (0:ℝ)<r.n := Nat.cast_pos.mpr hn
  have valid : r.Valid := by
    refine ⟨sz,gap,low,fs,small,pos,fun t a b => (comp t a b).1,?_,?_,?_⟩
    · apply (one_le_div (by norm_num : (0:ℝ)<1000)).mpr
      exact_mod_cast k1
    · have ct : (0:ℝ)<r.n.choose (r.h+1) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      unfold cap
      rw [div_le_div_iff₀ (by norm_num) ct,mul_comm _ (1000:ℝ)]
      rw [HallFixed.bin_eq,tail_eq (by omega)] at kb
      exact_mod_cast kb
    · rw [gain,val,div_le_div_iff₀ n0 q0]
      exact_mod_cast fin
  refine ⟨eq,?_,valid,fit,del,cov,fun t x y => (comp t x y).2,?_,?_,?_,?_⟩
  · subst d
    obtain ⟨bl,bh⟩ := of_decide_eq_true br
    rw [tail_eq htop] at bl
    rw [tail_eq (by omega)] at bh
    have t : threshold (r.h+1) = r.n-1 := by
      apply Nat.le_antisymm
      · exact Nat.find_min' (show ∃ v, r.h+1 ≤ v ∧ 2^(r.h+1) ≤ G v (r.h+1) from
          ⟨_,leaf_bound (embeds_double _)⟩) ⟨by omega,bh⟩
      · by_contra! h
        exact (not_le_of_gt bl) ((threshold_spec (r.h+1)).2.trans (Cutoffs.grows _ (by omega)))
    rw [t,Nat.sub_add_cancel hn]
  · have u : (220:ℝ) ≤ r.gain r.T := by
      rw [gain,val,le_div_iff₀ q0];exact_mod_cast early
    have comp := Real.log_le_log (by norm_num : (0:ℝ)<221)
      (by linarith only [u] : 221 ≤ 1+r.gain r.T)
    apply (le_div_iff₀ (mul_pos (by norm_num) valid.H_pos)).mpr
    linarith only [valid.H_le,comp,log221]
  · exact fun i hi => of_decide_eq_true (HallFixed.all_spec _ _ qw i hi)
  · rw [← total_fin (fun i => 2^(r.q i)) r.j] 
    exact space
  · exact PackedScore.certified _ (by decide) hu uu pp p0 le_rfl hp
      (fit.trans valid.start_le) valid.hlt.le le_rfl sp

end
end TreeAudit.Batch.Recipe

import TreeAudit.CommonBand
/-! A one-rectangle certificate for all the targets in a common band. -/
namespace TreeAudit.CommonBand
open Finset hiding val
open Route Refined PlanFixed PsiFixed FixedLine FeeFixed
variable {p : Program} {e : ExternalInit p} {i t T U F : ℕ}
noncomputable section

theorem coeff_mono (p : Program) (e : ExternalInit p) (T U : ℕ) :
    Monotone (coeff p e T U) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [coeff]
  exact le_max_left _ _

theorem control (hp : p.checked=true) (he : e.ok=true) (ok : check p e T U F=true)
    (ht : t ≤ T) (lo : p.start ≤ i) (hi : i < t) :
    weightBound (e.data hp he) t 1 i false 1
      (line p.Q (const (term p e T (t-i)))) := by
  let r := T-(t-i)
  let m := Reverse.mult p T r
  let d := Reverse.direct p T r
  have H := height ok
  have sub : r+(t-i)=T := by unfold r;omega
  have le : i ≤ r := by omega
  have endv : r+(t-i) ≤ p.stop := by omega
  have hQ := (Program.header (Program.validPlan hp)).1
  have tn : T ≤ p.n := by have := (Program.header (Program.validPlan hp)).2.2.1;omega
  have hm : mass (Program.plan (Program.validPlan hp)) t 1 i false ≤ val p.Q m := by
    refine (mul_le_mul_of_nonneg_left
      (scale (v:=t-i) hp ok lo le sub.le) (Nat.cast_nonneg (t-i+1))).trans ?_
    have h := Program.mult_bound hp (lo.trans le) (show r ≤ T by omega) H.le
    rw [show T-r=t-i by omega] at h
    unfold m
    rw [Reverse.mult_eq p tn]
    exact h
  have hd : PrefixBridge.productCap p.n p.stop p.ell i (t-i) ≤ val p.Q d := by
    apply (direct hp lo le endv).trans
    have h := Program.direct_bound hp (lo.trans le) (show r ≤ T by omega) H.le
    rw [show T-r=t-i by omega] at h
    unfold d
    rw [Reverse.direct_eq]
    exact h
  have hd' : 1+(e.data hp he).D i ≤ val p.Q (p.Q+e.D r) := by
    rw [val_add,val_eq _ hQ]
    exact add_le_add le_rfl (val_mono _ (D_mono ok lo le (by omega)))
  let x := min d (p.Q+e.D r)
  have bound : mass (Program.plan (Program.validPlan hp)) t 1 i false * val p.Q x ≤
      val p.Q (term p e T (t-i)) :=
    (mul_le_mul_of_nonneg_right hm (val_nn _ _)).trans (scaledMul_bound hQ m x)
  have nn : 0 ≤ mass (Program.plan (Program.validPlan hp)) t 1 i false :=
    mul_nonneg (Nat.cast_nonneg _) (scale_nn _ _ _)
  rcases le_total d (p.Q+e.D r) with a|a
  · left
    rw [show x=d from min_eq_left a] at bound
    simpa only [rank,show ¬ 2 ≤ 1 by decide,if_false,Nat.add_zero] using
      (mul_le_mul_of_nonneg_left hd nn).trans bound
  · right
    rw [show x=p.Q+e.D r from min_eq_right a] at bound
    have y := (mul_le_mul_of_nonneg_left hd' nn).trans bound
    have hh : 0 ≤ (e.data hp he).D i := val_nn _ _
    rw [one_mul]
    exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hh) nn).trans y,y⟩

def strip (hp : p.checked=true) (he : e.ok=true) (ok : check p e T U F=true)
    (ht : t ≤ T) : Strip (e.data hp he) t 1 (val p.Q U) where
  left := 0
  right := 1
  val i _ := line p.Q (const (coeff p e T U (t-i)))
  arg i _ := line p.Q (const (coeff p e T U (t-i-1)))
  mp i _ := line p.Q (const (term p e T (t-i)))
  blend _ _ := 1
  last := by simp [line,coeff,const]
  outer := by
    intro i _ _
    have eq : t-i-1 = t-(i+1) := by omega
    refine ⟨min_le_left _ _,?_,?_⟩ <;>
      simp [PrefixBridge.lowerAt,PrefixBridge.upperAt,eq,line,const]
  inner := fun h => False.elim (h rfl)
  step := by
    intro i lo hi c used
    have e0 := used.resolve_right (not_not.mpr rfl)
    subst c
    refine ⟨control hp he ok ht lo.le hi,?_⟩
    have hQ := (Program.header (Program.validPlan hp)).1
    have v : t-i=t-i-1+1 := by omega
    have step : Branch.psi (t-i+1) (val p.Q (coeff p e T U (t-i-1)))
        (val p.Q (term p e T (t-i))) ≤ val p.Q (coeff p e T U (t-i)) := by
      refine (poly_bound (k:=t-i+1) hQ (by omega) (val_nn _ _) (val_nn _ _) le_rfl le_rfl).trans ?_
      apply val_mono
      generalize t-i = k at v ⊢
      cases k with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [coeff]
        exact le_max_right _ _
    exact ⟨step,step⟩

theorem early (hp : p.checked=true) (he : e.ok=true) (ok : check p e T U F=true)
    (lo : p.start < t) (ht : t ≤ T) {l : ℕ}
    (hl : l ∈ lengths (Program.plan (Program.validPlan hp)) t) :
    Nonempty (Grid (e.data hp he) t l (val p.Q (p.moment t l)) (val p.Q (p.rate t l))) := by
  have m := (Program.marked_iff (Program.validPlan hp) lo.le (ht.trans (height ok).le)).mp hl
  obtain ⟨_,bound,norep,_,fixed⟩ := data_of ok lo.le ht
  have z : l = 1 ∧ p.last t=1 := by
    rw [Program.marked,norep] at m
    split at m
    · contradiction
    · rw [decide_eq_true_eq] at m
      omega
  obtain ⟨rfl,last⟩ := z
  obtain ⟨u,y⟩ := fixed last
  rw [u]
  refine ⟨⟨1,fun _ => strip hp he ok ht,fun _ h1 h2 => ⟨0,h1.le,h2⟩,val_nn _ _,?_⟩⟩
  intro k
  have f := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1).2.2
  have cost : (strip hp he ok ht).first = val p.Q (coeff p e T U (t-p.start-1)) := by
    rfl
  rw [cost, show (strip hp he ok ht).left = 0 from rfl,sub_zero,one_mul]
  exact val_mono _ ((coeff_mono p e T U (show t-p.start-1 ≤ T-p.start-1 by omega)).trans (f.trans y))

end
end TreeAudit.CommonBand

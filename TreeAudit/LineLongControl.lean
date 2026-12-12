import TreeAudit.LongControl
import TreeAudit.Pay

/-! A scalar certificate for Route.Control, valid for an arbitrary target.
The endpoint coefficient depends only on the current level. -/
namespace TreeAudit.LineLongControl
open Finset TreeAudit.Route TreeAudit.Branch TreeAudit.Assemble
open TreeAudit.PrefixBridge (Reachable)
open scoped Classical
noncomputable section
variable {n i t k : ℕ}

open TreeAudit.LongControl
variable {p : Plan n} {f : Fees p} {b : Tag n}
    {h : Cube n → ℝ} {F : Family n} {m : ℕ → ℝ}

theorem final_single {w : ℝ} (hw : 0 ≤ w) (hh : w ≤ 324/10000) (hm : m i=425/100000) :
    psi 2 (coeff m (i+1) 350 (i+1)) w ≤ coeff m (i+1) 350 i := by
  have h : coeff m (i+1) 350 (i+1) = 350 := by simp [coeff,den]
  rw [h]
  apply (psi_mono 2 (by norm_num) hw le_rfl hh).trans
  norm_num [psi,sum_range_succ,coeff,den,hm]

theorem second_single {w : ℝ} (hw : 0 ≤ w) (hh : w ≤ 156/100000)
    (hm : m i=72/100000) (hn : m (i+1)=425/100000) :
    psi 3 (coeff m (i+2) 350 (i+1)) w ≤ coeff m (i+2) 350 i := by
  have s : Ico i (i+2) = insert i {i+1} := by ext a;simp;omega
  have e : Ico (i+1) (i+2) = {i+1} := by ext a;simp
  have p : 0 ≤ coeff m (i+2) 350 (i+1) := by norm_num [coeff,den,e,hn]
  apply (psi_mono 3 p hw le_rfl hh).trans
  norm_num [psi,sum_range_succ,coeff,den,hm,hn,s,e]

def Dominates (p : Plan n) (f : Fees p) (h : Cube n → ℝ) (F : Family n) (b : Tag n) (m : ℕ → ℝ) : Prop :=
  ∀ i, p.start < i → i < b.due → ∀ A, A.card=i → Reachable F A →
    ∀ X ∈ b.ends A, (nBound b i A:ℝ)*path p h b A X ≤ m i ∨
      (i+1=b.due ∧ kBound b i A=2 ∧ f.U b=350 ∧
       (nBound b i A:ℝ)*path p h b A X ≤ 324/10000 ∧ m i=425/100000) ∨
      (i+2=b.due ∧ kBound b i A=3 ∧ f.U b=350 ∧
       (nBound b i A:ℝ)*path p h b A X ≤ 156/100000 ∧
       m i=72/100000 ∧ m (i+1)=425/100000)

def control (hb : b ∈ targets p)
    (pos : ∀ X, X.card ≤ p.stop → 0 < h X)
    (hnn : ∀ i, p.start ≤ i → i < b.due → 0 ≤ m i)
    (hp : 0 < den m b.due (f.U b) p.start)
    (hd : Dominates p f h F b m) : Control p f h F b where
  W i _ _ := coeff m b.due (f.U b) i
  x i _ _ := coeff m b.due (f.U b) (i+1)
  terminal := by intro A _;simp [coeff,den]
  pos := by
    intro i hi _ A _ _ X _
    have := hp.trans_le (den_mono hnn (hi.trans (Nat.le_succ _)))
    unfold coeff;positivity
  average := by
    intro i _ _ A ha _ X hx
    obtain ⟨eq,sub,_⟩ := Tag.mem_ends.mp hx
    rw [sum_const,nsmul_eq_mul,card_sdiff sub,eq,ha]
  update := by
    intro i hi ht A ha hr X hx
    have hk : 0 < kBound b i A := by unfold kBound Tag.childrenLimit;split <;> omega
    have h0 := hp.trans_le (den_mono hnn (hi.le.trans (Nat.le_succ _)))
    have hp' := path_nonneg hb pos hx
    rcases hd i hi ht A ha hr X hx with hdom|⟨eq,hk2,hu,hw,hm⟩|⟨eq,hk3,hu,hw,hm,hp1⟩
    · apply le_trans _ (coeff_step hnn hp hi.le ht hk)
      exact psi_mono _ (by unfold coeff;positivity)
        (mul_nonneg (by positivity) hp') le_rfl hdom
    · rw [hk2,hu,← eq]
      exact final_single (mul_nonneg (Nat.cast_nonneg _) hp') hw hm

    · rw [hk3,hu,← eq]
      exact second_single (mul_nonneg (Nat.cast_nonneg _) hp') hw hm hp1

end
end TreeAudit.LineLongControl

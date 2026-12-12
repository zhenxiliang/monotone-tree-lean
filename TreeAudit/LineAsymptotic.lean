import TreeAudit.LineBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace TreeAudit.LineAsymptotic

variable {d : ℕ}
theorem bounds (hd : 500 ≤ d) (he : d ≤ 699) :
    let n := threshold d+1
    768*n < 1000*d ∧ 1000*d < 771*n ∧ 650 ≤ n ∧
      1000*2^d < 325*n.choose d ∧ 1422*n.choose d < 1000*G n d := by
  obtain ⟨sz,_,lo,hi,u,k⟩ := LineBounds.bounds hd he
  exact ⟨lo,hi,sz,u,k⟩

theorem location (hd : 500 ≤ d) (he : d ≤ 699) :
    let n := threshold d+1
    768*n < 1000*d ∧ 1000*d < 771*n ∧ 650 ≤ n := by
  obtain ⟨lo,hi,sz,_,_⟩ := bounds hd he
  exact ⟨lo,hi,sz⟩

theorem bounds_real (hd : 500 ≤ d) (he : d ≤ 699) :
    let v := threshold d+1
    (768:ℝ)/1000 < (d:ℝ)/v ∧ (d:ℝ)/v < (771:ℝ)/1000 ∧ 650 ≤ v ∧
      (2:ℝ)^d/(v.choose d : ℝ) < 325/1000 ∧ (1422:ℝ)/1000 < (G v d:ℝ)/(v.choose d : ℝ) := by
  let v := threshold d+1
  have hn : 0 < (v : ℝ) := by unfold v; positivity
  have hc : 0 < (v.choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (show d ≤ v from (threshold_spec d).1.trans (Nat.le_succ _))
  obtain ⟨lo,hi,nn,u,k⟩ := bounds hd he
  have lo' : 768*(v:ℝ) < 1000*(d:ℝ) := by exact_mod_cast lo
  have hi' : 1000*(d:ℝ) < 771*(v:ℝ) := by exact_mod_cast hi
  have u' : 1000*(2:ℝ)^d < 325*(v.choose d : ℝ) := by exact_mod_cast u
  have k' : 1422*(v.choose d : ℝ) < 1000*(G v d : ℝ) := by exact_mod_cast k
  refine ⟨(lt_div_iff₀ hn).mpr ?_,(div_lt_iff₀ hn).mpr ?_,nn,
    (div_lt_iff₀ hc).mpr ?_,(lt_div_iff₀ hc).mpr ?_⟩
  · linarith only [lo']
  · linarith only [hi']
  · linarith only [u']
  · linarith only [k']

theorem dimensions (hd : 500 ≤ d) (he : d ≤ 699) :
    650 ≤ threshold d+1 ∧ threshold d+1 ≤ 910 := by
  obtain ⟨sz,top,_,_⟩ := LineBounds.bounds hd he
  exact ⟨sz,top⟩
end TreeAudit.LineAsymptotic

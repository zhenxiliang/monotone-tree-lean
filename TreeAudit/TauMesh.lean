import TreeAudit.TauStrip

/-! The two endpoint parameters select a single rectangle for an entire path.
The coefficient at the terminal layer can also depend on the rectangle. -/
namespace TreeAudit.Tau
open Finset Route Branch Assemble
open Refined (Line Data classOf)
open scoped Classical
noncomputable section
variable {n t l : ℕ} {p : Plan n} {a : Data p} {B : Family n} {h₀ : ℝ}

structure Mesh (a : Data p) (t l : ℕ) where
  count : ℕ
  u : Fin count → ℝ
  bin : ∀ k, Strip a t l (u k)
  cover : ∀ z w : ℝ, 0 < z → z ≤ w → w ≤ 1 →
    ∃ k, (bin k).left ≤ z ∧ z ≤ (bin k).right ∧ (bin k).low ≤ w ∧ w ≤ (bin k).high

namespace Mesh
variable (m : Mesh a t l)

def pick (B : Family n) (E : Cube n) : Fin m.count :=
  if h : E.card ≤ p.stop then
    let r := limits B a.ell a.hd a.hm h (Data.stop_lt p).le
    (m.cover _ _ (mul_pos a.hd (a.pos B E h)) r.1 r.2).choose
  else
    (m.cover 1 1 one_pos le_rfl le_rfl).choose

def selected (B : Family n) (E : Cube n) : Strip a t l (m.u (m.pick B E)) :=
  m.bin (m.pick B E)

theorem pick_spec {E : Cube n} (h : E.card ≤ p.stop) :
    (m.selected B E).left ≤ a.δ * a.kernel B E ∧
    a.δ * a.kernel B E ≤ (m.selected B E).right ∧
    (m.selected B E).low ≤ tau B p.stop a.ell a.δ a.M E ∧
    tau B p.stop a.ell a.δ a.M E ≤ (m.selected B E).high := by
  have r := limits B a.ell a.hd a.hm h (Data.stop_lt p).le
  unfold selected
  have k : m.pick B E = (m.cover _ _ (mul_pos a.hd (a.pos B E h)) r.1 r.2).choose := by
    rw [pick,dif_pos h]
  rw [k]
  exact (m.cover _ _ (mul_pos a.hd (a.pos B E h)) r.1 r.2).choose_spec

end Mesh

theorem initial_charge (good : a.Selected B h₀) {E : Cube n} (he : E.card ≤ p.stop)
    {z w K R₀ P : ℝ} (hz : z ≤ a.δ*a.kernel B E)
    (hw : tau B p.stop a.ell a.δ a.M E ≤ w) (hk : 0 ≤ K)
    (hr : a.M*a.δ + a.bound ≤ R₀) (hP : (w-z)*K ≤ P) :
    (∑ A ∈ B.filter (fun A => A ⊆ E), a.kernel B E / a.kernel B A * K) ≤ R₀ * P := by
  have hR := (PrefixBridge.R0_bound good a.hm).trans hr
  have hpos : 0 < a.M/h₀ := div_pos a.hm good.positive
  let r := tau B p.stop a.ell a.δ a.M E - a.δ * a.kernel B E
  have h0 : 0 ≤ r :=
    sub_nonneg.mpr (limits B a.ell a.hd a.hm he (Data.stop_lt p).le).1
  have e : ∑ A ∈ B.filter (fun A => A ⊆ E), a.kernel B E / a.kernel B A =
      a.M/h₀ * r := by
    have h : ∀ A ∈ B.filter (fun A => A ⊆ E), a.kernel B E / a.kernel B A =
        a.kernel B E / h₀ := by
      intro A ha
      rw [show a.kernel B A = h₀ from good.uniform A (mem_filter.mp ha).1]
    rw [sum_congr rfl h,sum_const,nsmul_eq_mul,← mul_div_assoc,div_mul_eq_mul_div]
    exact congrArg (· / h₀) (charge B a.ell a.hm E)
  rw [← sum_mul,e,mul_assoc]
  exact mul_le_mul hR ((mul_le_mul_of_nonneg_right (sub_le_sub hw hz) hk).trans hP)
    (mul_nonneg h0 hk) (hpos.le.trans hR)

end
end TreeAudit.Tau

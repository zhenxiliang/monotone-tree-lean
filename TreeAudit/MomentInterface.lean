import TreeAudit.MomentRows
import TreeAudit.MomentControl

/-! Numerical interface for the moment criterion. J here excludes μ. -/
namespace TreeAudit.Moment
open Finset Route Refined
open scoped Classical
noncomputable section
variable {n : ℕ} {p : Plan n}

/-- Sufficient terminal amplitude for a strip. -/
def Start (a : Data p) (t l : ℕ) (U low u : ℝ) : Prop :=
  if 2 ≤ l then
    let c := (p.rule t).ceiling (n-t)
    rise (Real.log (1+U*c)/c) (min c (1+(a.ell:ℝ)/(n-t:ℕ)*(1-low))) ≤ u
  else U ≤ u

structure Grid (a : Data p) (t l : ℕ) (U P : ℝ) where
  mesh : Tau.Mesh a t l
  start : ∀ k, Start a t l U (mesh.bin k).low (mesh.u k)
  nn : 0 ≤ P
  pay : ∀ k, ((mesh.bin k).high - (mesh.bin k).left) * (mesh.bin k).first ≤ P

/-- Either the elementary τ cap or any one of the tangent bounds suffices. -/
def EndCap (a : Data p) (m left high P : ℝ) : Prop :=
  high - left ≤ P ∨ ∃ k : ℕ, offset a.ell k < 1 ∧
    0 ≤ residual a.ell k p.start a.M m ∧
    (1-left*(1+residual a.ell k p.start a.M m/a.δ))/(1-offset a.ell k) ≤ P

/-- The endpoint payment. An empty cell (P ≤ 0) need not pay anything. -/
def EndPay (a : Data p) (m D J K left right high first : ℝ) : Prop :=
  ∃ P : ℝ, EndCap a m left high P ∧
    (0 < P → 0 < right ∧ right ≤ 1 ∧
      (right/a.δ) * rise (K*first) P / tilt D (a.δ*(1/right-1)) ≤ J)

structure Final (a : Data p) (U R₀ m D μ J : ℝ) where
  mesh : Tau.Mesh a p.stop 0
  start : ∀ k, U ≤ mesh.u k
  K : ℝ
  mass : initialRate p R₀ 1 p.stop 0 ≤ K
  pos : 0 < D
  smooth : a.bound / a.M ≤ D
  mean : (2:ℝ)^p.start / a.M * (n-p.start).choose (p.stop-p.start) ≤
    (n.choose p.stop:ℝ)*μ
  nn : 0 ≤ J
  pay : ∀ k, EndPay a m D J K (mesh.bin k).left (mesh.bin k).right
    (mesh.bin k).high (mesh.bin k).first

end
end TreeAudit.Moment

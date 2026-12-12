import TreeAudit.Pay
import TreeAudit.CompactBudgets
import TreeAudit.CompactPathScale

/-! Interface between the exact target criterion and the analytic estimates. -/
namespace TreeAudit.CompactLongShape
open Finset Route CompactPathScale Assemble
noncomputable section
variable {n : ℕ}

def slack (d i : ℕ) : ℝ :=
  if d ≤ i+2 then 11 else if d ≤ i+3 then 4 else if d ≤ i+8 then 2 else 0

def early (n d t l : ℕ) (U D : ℝ) : Prop :=
  t+9 ≤ d ∧ t₀ n ≤ t ∧ l=1 ∧ U=350 ∧
  ((n:ℝ)-t)/(2*H)*Real.log 351 ≤ Real.log D

def groups (n d t l : ℕ) (U D : ℝ) : Prop :=
  d ≤ t+8 ∧ t+2 ≤ d ∧ t₀ n ≤ t ∧ l ≤ n-t ∧
    ((t+4 ≤ d ∧ l=3 ∧ U=19) ∨ (t+3=d ∧ l=5 ∧ U=5) ∨ (t+2=d ∧ l=12 ∧ U=18/10)) ∧
  CompactBudgets.B n t l/H*Real.log (1+U*H) ≤ Real.log D

def final (n d t l : ℕ) (U D : ℝ) : Prop :=
  let g := ((n-t:ℕ):ℝ)
  t=d-1 ∧ l=0 ∧ U=33/(n:ℝ) ∧ Real.log ((n.choose t:ℝ)/10)+(14/10*g^2/2-g)*Real.log (1+U) ≤ Real.log D

structure Spec (d j : ℕ) (p : Plan n) (f : Fees p) : Prop where
  start : p.start=j
  stop : p.stop=d-1
  room : ∀ i ∈ Ico j (d-1), (p.rule i).room=((n-i:ℕ):ℝ)/H
  sl : ∀ i ∈ Ico j (d-1), (p.rule i).slack=slack d i
  before : ∀ b ∈ targets p, p.start < b.due
  cases : ∀ b ∈ targets p,
     early n d b.due b.length (f.U b) (f.D b) ∨
     groups n d b.due b.length (f.U b) (f.D b) ∨
     final n d b.due b.length (f.U b) (f.D b)

def saved (n d t : ℕ) : ℝ := (if t+9 ≤ d then 9/1000 else 1/100) * (n:ℝ)
def Success (d : ℕ) (p : Plan n) (f : Fees p) (h : Cube n → ℝ) (F : Family n) : Prop :=
  ∀ b ∈ targets p, ∃ R : ℝ, f.Q h p.start F b ≤ Real.exp R / f.D b ∧
    saved n d b.due < Real.log (f.D b) - R - Real.log (population n b.due b.length : ℝ)

end
end TreeAudit.CompactLongShape

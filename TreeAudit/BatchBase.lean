import TreeAudit.PackedScore
import TreeAudit.Pay
import TreeAudit.FlatHall

namespace TreeAudit.Batch
open Finset Route PsiFixed

/-- Integer inputs for a depth. Values of delta and u are in Q units.
P, U, K, D are in thousandths. The smoothed layer h is the parent
layer of the final Hall matching. -/
structure Recipe where
  n : ℕ
  h : ℕ
  j : ℕ
  L : ℕ
  Q : ℕ
  delta : ℕ
  D : ℕ
  P : ℕ
  U : ℕ
  K : ℕ
  q : ℕ → ℕ
  u : ℕ → ℕ

namespace Recipe
variable (r : Recipe)

def start := r.n/4
def T := r.h-7
def g := r.n-r.h
def target (t : ℕ) := max t r.T
def len (t : ℕ) :=
  if t=r.h then 0 else if r.h ≤ t+1 then 15 else if r.h ≤ t+2 then 3
  else if r.h ≤ t+6 then 2 else 1
def slack (t : ℕ) := r.len t - 1
def amount (t : ℕ) := r.u (r.h-r.target t)

noncomputable section

def H : ℝ := ((r.g+r.L:ℕ):ℝ) / r.g
def M : ℝ := (2*((r.h:ℝ)/r.n))^r.j
def gain (t : ℕ) : ℝ := val r.Q (r.amount t)
def cap : ℝ := (r.K:ℝ)/1000
def demand (t : ℕ) : ℝ :=
  ((r.n-t:ℕ):ℝ) / (2*r.H)
def group (t : ℕ) : ℝ :=
  (r.len t:ℝ) * ((((r.n-t:ℕ):ℝ) - (r.slack t:ℝ)*r.H)/2-r.H)

def price (t : ℕ) : ℝ :=
  if t=r.h then (r.n.choose t:ℝ)/10 * FlatHall.price r.n t r.cap (r.gain t)
  else if r.len t=1 then (1+r.gain t) ^ r.demand t
  else (1+r.gain t*r.H) ^ (r.group t/r.H)

structure Valid : Prop where
  size : 375 ≤ r.n
  gap : 229*r.n ≤ 1000*r.g
  low : r.start ≤ r.T
  fits : r.j < r.start
  small : 3*r.L ≤ r.g
  qpos : 0 < r.Q
  upos : ∀ t, r.T ≤ t → t ≤ r.h → 0 < r.amount t
  cap1 : 1 ≤ r.cap
  capacity : r.cap ≤ (G r.n (r.h+1):ℝ) / (r.n.choose (r.h+1):ℝ)
  finalU : 15/(r.n:ℝ) ≤ r.gain r.h

end
end Recipe
end TreeAudit.Batch

import TreeAudit.BatchBase
import TreeAudit.ReverseProducts

/-! Kernel-evaluable recurrence, indexed by distance from a target. The
leftmost active target interval is represented by its last time T. -/
namespace TreeAudit.Batch.Recipe
open TreeAudit.Route TreeAudit.PsiFixed TreeAudit.HallFixed TreeAudit.SpectralFixed
open TreeAudit.FeeFixed TreeAudit.LogFixed
variable (r : Recipe)

def span (i : ℕ) := (r.n-i)*r.g
def free (i : ℕ) := r.span i-r.slack i*(r.g+r.L)
def anum (t : ℕ) := product (fun i => r.span (r.T+i)) (t-r.T)
def aden (t : ℕ) := product (fun i => r.free (r.T+i)) (t-r.T)
def capH (v : ℕ) := up (r.Q*(r.g+r.L)^v) (r.g^v)
def capX (i : ℕ) :=
  let m := bin (r.n-r.j) (i-r.j)
  let b := bin (r.h-r.j) (i-r.j)
  r.Q + up (r.D*r.Q*r.Q*(m+b)) (2000*r.delta*b)
def capG := r.Q + up (r.Q*r.Q*r.n^r.j) (r.delta*r.h^r.j)
def limit (t v : ℕ) :=
  let dir := r.capH (v + if 2 ≤ r.len t then 1 else 0)
  if v ≤ 28 then dir
  else if t-v ≤ r.j+55 then r.capX (t-v)
  else r.capG

def width (t : ℕ) := Tag.width r.n t (r.len t)
def massAt (t v : ℕ) :=
  up (max (v*r.width t) (v+1) * 2^v * r.anum t * r.limit t v)
     (r.aden t * Reverse.diagonal (r.n-t) v)

def step (t v a : ℕ) :=
  let m := r.massAt t v
  if 2*r.Q*r.Q ≤ a*m ∨ v ≤ 4 then
    max (poly r.Q a m (v+1)) (poly r.Q a m (v+r.width t))
  else up (2*a*r.Q*r.Q) (2*r.Q*r.Q-a*m)

def chain (t : ℕ) : ℕ → ℕ
  | 0 => r.amount t
  | v+1 => max (chain t v) (r.step t (v+1) (chain t v))

def rawN (t : ℕ) :=
  (if t=r.T then 2*(t+1-r.j) else keyCount r.n t (r.len t) * reuse r.j t (r.len t)) * 2^(t-r.j) * r.anum t *
    (2*r.h)^r.j * (r.delta*1000+r.D*r.Q)
def rawD (t : ℕ) :=
  bin (r.n-r.j) (t-r.j) * r.aden t * r.n^r.j * 1000

def loss (t : ℕ) :=
  let rate := r.chain t (t-r.j-1)
  up (r.rawN t * rate) (r.rawD t * r.Q)

def count (t : ℕ) :=
  if t=r.h then 10
  else if r.len t = 1 then bin r.n (t+1)
  else bin r.n t * bin (r.n-t) (r.len t)

def exponentN (t : ℕ) :=
  if t=r.h then r.K*r.g^2-2000*r.g
  else if r.len t=1 then (r.n-t)*r.g
  else r.len t*((r.n-t)*r.g-(r.len t+1)*(r.g+r.L))
def exponentD (t : ℕ) :=
  if t=r.h then 2000 else 2*(r.g+r.L)

def logTop (t : ℕ) :=
  if 2 ≤ r.len t then r.Q*r.g+r.amount t*(r.g+r.L) else r.Q+r.amount t
def logBot (t : ℕ) :=
  if 2 ≤ r.len t then r.Q*r.g else r.Q
def reward (t : ℕ) :=
  powerLog r.Q (r.logTop t) (r.logBot t) (r.exponentN t) (r.exponentD t)

def pays (t : ℕ) : Bool :=
  decide (r.loss t + hi r.Q (r.count t) + hi r.Q r.n < r.reward t)

end TreeAudit.Batch.Recipe

import TreeAudit.Pay

/-!
All data for the refined A test after choosing a prefix distribution.
The conditions on a strip are scalar conditions.  They mention neither
cube labels nor the selected matrix. Endpoints may be rounded *up*,
and the final choice of a constant or a sloped bound is explicit.
-/

namespace TreeAudit.Refined
open TreeAudit Route Branch PrefixBridge Assemble Finset
noncomputable section
open scoped Classical

structure Line where
  lo : ℝ
  hi : ℝ
  nonneg : 0 ≤ lo
  mono : lo ≤ hi

namespace Line

def eval (a : Line) (x : ℝ) := mix x a.lo a.hi

theorem eval_ns (a : Line) {x : ℝ} (h : 0 ≤ x) (hh : x ≤ 1) : 0 ≤ a.eval x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hh) a.nonneg)
    (mul_nonneg h (a.nonneg.trans a.mono))

theorem eval_le (a : Line) {x : ℝ} (h : 0 ≤ x) (hh : x ≤ 1) : a.eval x ≤ a.hi :=
  (mix_le h hh a.mono (le_refl a.hi)).trans (by unfold mix;apply le_of_eq;ring)

theorem propagated (a m v : Line) (k : ℕ) {x y z : ℝ}
    (hu : 0 ≤ z) (hz : z ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bx : x ≤ a.eval z) (by' : y ≤ m.eval z)
    (lo : psi k a.lo m.lo ≤ v.lo) (hi : psi k a.hi m.hi ≤ v.hi) :
    psi k x y ≤ v.eval z :=
  (psi_mono k hx hy bx by').trans ((psi_chord k hu hz a.nonneg m.nonneg a.mono m.mono).trans
    (mix_le hu hz lo hi))

end Line

variable {n : ℕ} {p : Plan n}

structure Data (p : Plan n) where
  ell : ℕ
  δ : ℝ
  M : ℝ
  bound : ℝ
  D : ℕ → ℝ
  hd : 0 < δ
  hm : 0 < M
  hb : 0 ≤ bound
  admissible : Admissible n p.start p.stop δ M bound D
  room : ∀ i, p.start ≤ i → i < p.stop →
      (p.rule i).room = ((n-i:ℕ):ℝ) -
        (ell:ℝ)*((n-p.stop:ℕ):ℝ)/(((n-p.stop:ℕ):ℝ)+ell)

namespace Data
variable (a : Data p)
def kernel (B : Family n) := H B p.stop a.ell a.δ a.M
def norm (B : Family n) := u B p.stop a.ell a.δ a.M a.D
def Selected (B : Family n) (h₀ : ℝ) :=
  Prefix.Good n p.start p.stop a.ell a.δ a.M a.bound B h₀

theorem stop_lt (p : Plan n) : p.stop < n := by have := p.space;omega

theorem valid (B : Family n) (i : ℕ) (lo : p.start ≤ i) (hi : i < p.stop) :
    Kernel (p.rule i) (a.kernel B) i :=
  kernel_of_smooth hi (stop_lt p) B _ a.hd a.hm (a.room i lo hi)

theorem pos (B : Family n) (A : Cube n) (ha : A.card ≤ p.stop) :
    0 < a.kernel B A := H_pos _ _ a.hd a.hm ha (stop_lt p).le

variable {B : Family n} {h₀ : ℝ}
theorem in_unit (sel : a.Selected B h₀) {A : Cube n} (hr : Reachable B A)
    (ha : A.card ≤ p.stop) : 0 ≤ a.norm B A ∧ a.norm B A ≤ 1 :=
  u_bounds sel a.hd a.hm a.admissible hr ha

theorem z_le (B : Family n) (A : Cube n) (ha : A.card ≤ p.stop) :
    a.δ*a.kernel B A ≤ 1 := by
  have hs : 0 ≤ a.M*(1-a.δ*a.kernel B A) := le_trans
    (mul_nonneg (Nat.cast_nonneg _) (a.pos B A ha).le)
    (Swap.smooth_pay B a.ell a.hd a.hm ha (stop_lt p).le)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hs a.hm)

end Data

/-- A group charges a column one rank higher than its terminal labels. -/
def rank (t l : ℕ) := t + if 2 ≤ l then 1 else 0

def N (n t l i : ℕ) (inside : Bool) :=
  if inside then (t-i)*Tag.width n t l else t-i+1

def K (n t l i : ℕ) (inside : Bool) :=
  if inside then t-i+Tag.width n t l else t-i+1

def used (l : ℕ) (inner : Bool) := inner = false ∨ l ≠ 1

def mass (p : Plan n) (t l i : ℕ) (inner : Bool) :=
  (N n t l i inner : ℝ) * Route.scale p i (t-i)

def weightBound (a : Data p) (t l i : ℕ) (inner : Bool) (z : ℝ) (m : Line) : Prop :=
  (mass p t l i inner * productCap n p.stop a.ell i (rank t l-i) ≤ m.lo) ∨
  (mass p t l i inner * z ≤ m.lo ∧
   mass p t l i inner * (z*(1+a.D i)) ≤ m.hi)

/-- One entry per interval of the normalized endpoint weight z.
The interpolated coefficients at layer i are val i false (outer)
and val i true (inner). At the starting layer only arg is used. -/
structure Strip (a : Data p) (t l : ℕ) (U : ℝ) where
  left : ℝ
  right : ℝ
  val : ℕ → Bool → Line
  arg : ℕ → Bool → Line
  mp : ℕ → Bool → Line
  blend : ℕ → Bool → ℝ
  last : (val t false).lo = U ∧ (val t false).hi = U
  outer : ∀ i, p.start ≤ i → i < t →
    rho n p.stop p.start i (t-i) a.D ≤ blend i false ∧
    lowerAt (blend i false) (val (i+1) false).lo (val (i+1) false).hi ≤ (arg i false).lo ∧
    upperAt (blend i false) (val (i+1) false).lo (val (i+1) false).hi ≤ (arg i false).hi
  inner : l ≠ 1 → ∀ i, p.start ≤ i → i < t →
    (1 < t-i → rho n p.stop p.start i (t-i-1) a.D ≤ blend i true) ∧
    (val (i+1) false).hi + ((t-i-1:ℕ):ℝ) *
       lowerAt (blend i true) (val (i+1) true).lo (val (i+1) true).hi ≤
         ((t-i:ℕ):ℝ)*(arg i true).lo ∧
    (val (i+1) false).hi + ((t-i-1:ℕ):ℝ) *
       upperAt (blend i true) (val (i+1) true).lo (val (i+1) true).hi ≤
         ((t-i:ℕ):ℝ)*(arg i true).hi
  step : ∀ i, p.start < i → i < t → ∀ c, used l c →
    weightBound a t l i c right (mp i c) ∧
    psi (K n t l i c) (arg i c).lo (mp i c).lo ≤ (val i c).lo ∧
    psi (K n t l i c) (arg i c).hi (mp i c).hi ≤ (val i c).hi

def Strip.first {a : Data p} {t l : ℕ} {U : ℝ} (s : Strip a t l U) :=
  if l=1 then (s.arg p.start false).hi
    else max (s.arg p.start false).hi (s.arg p.start true).hi

/-- A finite grid with coverage, allowing both uniform and nonuniform bins. -/
structure Grid (a : Data p) (t l : ℕ) (U P : ℝ) where
  count : ℕ
  bin : Fin count → Strip a t l U
  cover : ∀ z : ℝ, 0 < z → z ≤ 1 →
    ∃ k, (bin k).left ≤ z ∧ z ≤ (bin k).right
  nn : 0 ≤ P
  pay : ∀ k, (1-(bin k).left)*(bin k).first ≤ P

def classOf (b : Tag n) (A : Cube n) : Bool := decide (b.inside A)

theorem class_used {b : Tag n} (hb : b ∈ targets p) (A : Cube n) :
    used b.length (classOf b A) := by
  by_cases hi : b.inside A
  · right
    have h := (valid_tag hb).2.2
    have m := (Tag.inside_iff.mp hi).1
    cases b with
    | group C T =>
      have ht : 2 ≤ T.card := h.2.1
      rw [Tag.length];omega
    | hall => exact Nat.zero_ne_one
    | single => exact False.elim m
  · exact Or.inl (decide_eq_false hi)

theorem rank_eq {b : Tag n} (hb : b ∈ targets p) :
    b.height = rank b.due b.length := by simp [Tag.height,rank,Tag.many_iff hb]

theorem class_N (b : Tag n) (i : ℕ) (A : Cube n) :
    N n b.due b.length i (classOf b A) = nBound b i A := by
  simp [N,nBound,Tag.endsLimit,classOf]

theorem class_K (b : Tag n) (i : ℕ) (A : Cube n) :
    K n b.due b.length i (classOf b A) = kBound b i A := by
  simp [K,kBound,Tag.childrenLimit,classOf]

end
end TreeAudit.Refined

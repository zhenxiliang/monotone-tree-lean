import TreeAudit.Chain
import TreeAudit.RoundingLaw

/-!
Sufficient inequalities for the A method. A certificate consists of a prefix,
nonnegative potentials, a strict initial bound, local fractional data and
the comparisons of the expiring terms with witnesses and shadow thresholds.
It does not contain a completed tree, a Hall hypothesis, a rounded assignment
or a probabilistic law. The existence of this certificate for the given JSON
data is a separate obligation.
-/
namespace TreeAudit.Reduction
open Finset Assemble Incidence Candidate Hall Potential Chain
noncomputable section
open scoped Classical

variable {n : ℕ} {τ : Type} {t : ℕ}
abbrev Signal (n : ℕ) (τ : Type) := ℕ → Family n → τ → ℝ

/-- The expiring part dominates the normalized sum over centers, for
every allowed integer shadow size. -/
def Covers (n t e : ℕ) (G : Family n) (q : ℝ) (leaf : Bool) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ x, Eligible n t leaf x →
    (e:ℝ)+1 ≤ cutoff leaf x (n-t) ∧
    (∑ C ∈ (univ : Cube n).powersetCard t, (1+a)^(near G C).card) ≤
        q * value (n-t) e a leaf x

theorem toBudget {e : ℕ} {G : Family n} {q : ℝ} {leaf : Bool}
    (hq : q < 1) (cover : Covers n t e G q leaf) :
    ∃ a : ℝ, 0 < a ∧ Budget n t e G a leaf := by
  obtain ⟨a,ha,h⟩ := cover
  refine ⟨a,ha,fun x hx => ?_⟩
  have r := h x hx
  have pos : 0 < value (n-t) e a leaf x := by
    have cp := r.1
    unfold value
    dsimp only
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  exact ⟨r.1,r.2.trans_lt (by simpa using mul_lt_mul_of_pos_right hq pos)⟩

/-- Explicit local input; the row estimate is the inequality from A10-A12. -/
structure Local (T : Finset τ) (due : τ → ℕ) (Q : Signal n τ)
    (i beta : ℕ) (F G : Family n) where
  good : Finset ↥F
  sub : good ⊆ marked F G
  beta_pos : 0 < beta
  witnesses : τ → Finset ↥F
  capacity : τ → ℕ
  cover : marked F G \ good ⊆ (T.filter (fun b => due b = i)).biUnion witnesses
  slots : ∀ b ∈ T.filter (fun b => due b = i), beta=1 ∨ (witnesses b).card ≤ capacity b
  mult : ∀ b ∈ T.filter (fun b => due b = i), 0 < capacity b
  payment : ∀ b ∈ T.filter (fun b => due b = i),
    (witnesses b).Nonempty → (capacity b : ℝ) / beta ≤ Q i G b
  x : ↥good → Cube n → ℝ
  feasible : Rounding.Feasible x
  support : ∀ a y, 0 < x a y → y ∈ upper a.val.val
  cap : ↥good → Cube n → ℝ
  bound : ∀ a y, x a y ≤ cap a y
  V : τ → ↥good → ℝ
  Z : τ → Cube n → ℝ
  D : τ → ℝ
  denom : ∀ b ∈ alive T due (i+1), 0 < D b
  pos : ∀ b ∈ alive T due (i+1), ∀ y, 0 ≤ Z b y
  left : ∀ b ∈ alive T due (i+1), (∏ a, (1 + V b a)) / D b ≤ Q i G b
  right : ∀ b ∈ alive T due (i+1), ∀ W, Picked F G W beta →
    Q (i+1) W b ≤ (∏ y ∈ W, (1+Z b y)) / D b
  row : ∀ b ∈ alive T due (i+1), ∀ a, (∏ y, (1+cap a y*Z b y)) ≤ 1+V b a

theorem select {T : Finset τ} {due : τ → ℕ} {Q : Signal n τ}
    {i beta : ℕ} {F G : Family n}
    (h : Local T due Q i beta F G)
    (pos : ∀ b ∈ alive T due i, 0 ≤ Q i G b)
    (small : total T due Q i G < 1) :
    ∃ W, Picked F G W beta ∧ total T due Q (i+1) W < 1 := by
  have nn : ∀ b ∈ T.filter (fun b => due b = i), 0 ≤ Q i G b := by
    intro b hb
    obtain ⟨hb,he⟩ := mem_filter.mp hb
    exact pos b (mem_filter.mpr ⟨hb,he.ge⟩)
  have less := shortage _ _ _ _ _ h.beta_pos h.cover h.slots h.mult nn h.payment
    ((current_le_total pos).trans_lt small)
  let step : ℕ → Family n → Family n → Prop := fun _ _ W => Picked F G W beta
  have law : Potential.Law T due Q step i G := by
    apply RoundingLaw.toPotential_le T due Q step i G h.feasible
      (fun f => univ.image f) id h.cap h.V h.Z h.D _ h.bound h.denom h.pos h.left h.right h.row
    intro m inj ok
    exact ⟨⟨h.good,h.sub,less,m,inj,fun p => h.support _ _ (ok p),rfl⟩,by ext y; simp⟩
  exact successful_step pos small law

theorem criterion (T : Finset τ) (due : τ → ℕ) (Q : Signal n τ)
    {j h : ℕ} (hj : j ≤ h) (gap : 2 ≤ n-h)
    (e beta : ℕ → ℕ)
    (base : ∃ A, Realized n j A ∧ total T due Q j A < 1)
    (positive : ∀ i, j ≤ i → i ≤ h → ∀ G, ∀ b ∈ alive T due i, 0 ≤ Q i G b)
    (loss : ∀ i, j ≤ i → i < h → 2*(e i+beta i-1) ≤ e (i+1))
    (localData : ∀ i, j ≤ i → i < h → ∀ F G,
      Realized n i F → G ⊆ F → (F \ G).card ≤ e i → current T due Q i G < 1 →
      ((e i=0 ∧ beta i=1) ∨ Covers n i (e i) G (current T due Q i G) false) ∧
      Nonempty (Local T due Q i (beta i) F G))
    (last : ∀ G, current T due Q h G < 1 → Covers n h (e h) G (current T due Q h G) true) :
    Embeds (h+1) n := by
  apply from_invariant hj gap e beta (fun i G => total T due Q i G < 1) base loss
  · intro i lo hi F G hF sub few small
    have pos := positive i lo hi.le G
    have low := (current_le_total pos).trans_lt small
    obtain ⟨cover,⟨H⟩⟩ := localData i lo hi F G hF sub few low
    exact ⟨cover.imp_right (toBudget low),select H pos small⟩
  · intro G small
    have low := (current_le_total (positive h hj le_rfl G)).trans_lt small
    exact toBudget low (last G low)
end
end TreeAudit.Reduction

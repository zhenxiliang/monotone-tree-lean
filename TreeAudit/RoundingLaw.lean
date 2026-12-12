import TreeAudit.Rounding
import TreeAudit.Assign
import TreeAudit.Potential

/-! A5, the simultaneous probabilistic statement. A single finite law controls
all nonnegative product tests and preserves each column marginal exactly. -/
namespace TreeAudit.RoundingLaw
open Finset TreeAudit.Rounding
open scoped Classical
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

abbrev Assignment (I J : Type*) := I × Bool → J

def occupied (f : Assignment I J) (j : J) : ℝ := if j ∈ Set.range f then 1 else 0

def test (z y : J → ℝ) : ℝ := ∏ j, (1 + z j * y j)

structure Law (x : I → J → ℝ) (p : Assignment I J → ℝ) : Prop where
  nonneg : ∀ f, 0 ≤ p f
  mass : (∑ f, p f) = 1
  legal : ∀ f, 0 < p f → Function.Injective f ∧ ∀ a, 0 < x a.1 (f a)
  mean : ∀ j, (∑ f, p f * occupied f j) = cols x j
  products : ∀ z : J → ℝ, (∀ j, 0 ≤ z j) →
    ∑ f, p f * test z (occupied f) ≤ test z (cols x)

variable {x D : I → J → ℝ}

theorem concentrated (h : Feasible x) (hi : ∀ j, cols x j = 0 ∨ cols x j = 1) :
    ∃ p, Law x p := by
  obtain ⟨g,inj,pos,range⟩ := TreeAudit.Assign.assign h.nonneg h.rows h.cap hi
  have eq : occupied g = cols x := by
    funext j
    unfold occupied
    by_cases hj : j ∈ Set.range g
    · rw [if_pos hj]
      exact ((range j).mp hj).symm
    · rw [if_neg hj]
      exact ((hi j).resolve_right (fun h1 => hj ((range j).mpr h1))).symm
  refine ⟨fun f => if f = g then 1 else 0, ?_⟩
  constructor
  · intro f; by_cases h : f = g <;> simp [h]
  · simp
  · intro f hf
    by_cases h : f = g
    · subst f; exact ⟨inj,pos⟩
    · simp [h] at hf
  · intro j; simp [ite_mul,eq]
  · intro z _; simp [ite_mul,eq]

theorem mix_eval {α : Type*} [Fintype α] (p q f : α → ℝ) (u t : ℝ) :
    (∑ i, ((u*p i+t*q i)/(u+t)) * f i) =
      (u*(∑ i, p i*f i)+t*(∑ i, q i*f i))/(u+t) := by
  simp only [div_eq_mul_inv,mul_sum,← sum_add_distrib,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem simultaneous (h : Feasible x) : ∃ p, Law x p := by
  induction r : rank x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hi : ∀ j, cols x j = 0 ∨ cols x j = 1
    · exact concentrated h hi
    push_neg at hi
    obtain ⟨a,ha0,ha1⟩ := hi
    have ha : 0 < cols x a ∧ cols x a < 1 :=
      ⟨lt_of_le_of_ne (h.lower a) ha0.symm,lt_of_le_of_ne (h.cap a) ha1⟩
    obtain ⟨b,hne,_,hb,D,hD⟩ := another h ha
    obtain ⟨t,ht,pt,ps,pr⟩ := endpoint h hD hne ha.2 hb
    obtain ⟨u,hu,qt,qs,qr⟩ := endpoint h hD.neg hne.symm hb ha.2
    obtain ⟨p,hp⟩ := ih _ (pr.trans_eq r) pt rfl
    obtain ⟨q,hq⟩ := ih _ (qr.trans_eq r) qt rfl
    have hden := add_pos hu ht
    refine ⟨fun f => (u*p f+t*q f)/(u+t),?_⟩
    constructor
    · intro f
      exact div_nonneg (add_nonneg (mul_nonneg hu.le (hp.nonneg f))
        (mul_nonneg ht.le (hq.nonneg f))) hden.le
    · simpa [hp.mass,hq.mass,div_self hden.ne'] using mix_eval p q (fun _ => 1) u t
    · intro f hf
      by_cases hf1 : 0 < p f
      · obtain ⟨inj,ok⟩ := hp.legal f hf1
        exact ⟨inj,fun a => lt_of_le_of_ne (h.nonneg _ _) fun e =>
          (ok a).ne' (ps _ _ e.symm)⟩
      have hf2 : 0 < q f := by
        by_contra hn
        have hp0 := le_antisymm (not_lt.mp hf1) (hp.nonneg f)
        have hq0 := le_antisymm (not_lt.mp hn) (hq.nonneg f)
        simp [hp0,hq0] at hf
      obtain ⟨inj,ok⟩ := hq.legal f hf2
      exact ⟨inj,fun a => lt_of_le_of_ne (h.nonneg _ _) fun e =>
        (ok a).ne' (qs _ _ e.symm)⟩
    · intro j
      rw [mix_eval p q (fun f => occupied f j) u t, hp.mean,hq.mean,
        flux_shift hD,flux_shift hD.neg,div_eq_iff hden.ne']
      ring
    · intro z hz
      rw [mix_eval p q (fun f => test z (occupied f)) u t,div_le_iff₀ hden,mul_comm (test _ _)]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hp.products z hz) hu.le)
        (mul_le_mul_of_nonneg_left (hq.products z hz) ht.le)).trans
          (concave z _ _ _ hz h.lower hne ht hu (flux_shift hD t) (flux_shift hD.neg u))


variable {σ τ : Type*}

/-- Push the common law through an arbitrary repair/next-state map.
Distinct assignments may result in the same state. Only positive-probability
assignments need be valid. -/
theorem push (h : Feasible x) (next : Assignment I J → σ) (kept : σ → Finset J)
    (ok : σ → Prop)
    (preserve : ∀ f, Function.Injective f → (∀ a, 0 < x a.1 (f a)) →
      ok (next f) ∧ kept (next f) = univ.image f) :
    ∃ (W : Finset σ) (q : σ → ℝ),
      (∀ w ∈ W, ok w) ∧ (∀ w ∈ W, 0 ≤ q w) ∧ (∑ w ∈ W, q w) = 1 ∧
      ∀ z : J → ℝ, (∀ j ∈ univ, 0 ≤ z j) →
        (∑ w ∈ W, q w * ∏ j ∈ univ, (1+z j*(if j ∈ kept w then (1:ℝ) else 0))) ≤
          ∏ j ∈ univ, (1+(∑ i ∈ univ, x i j)*z j) := by
  obtain ⟨p,hp⟩ := simultaneous h
  let F := univ.filter (fun f => 0 < p f)
  let W := F.image next
  let q := fun w => ∑ f ∈ F, if next f = w then p f else 0
  have valid (f) (hf : f ∈ F) : ok (next f) ∧ kept (next f) = univ.image f := by
    obtain ⟨inj,pos⟩ := hp.legal f (mem_filter.mp hf).2
    exact preserve f inj pos
  have transfer (g : σ → ℝ) :
      ∑ w ∈ W, q w * g w = ∑ f ∈ F, p f * g (next f) := by
    unfold q
    simp only [sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro f hf
    rw [sum_ite_eq]
    exact if_pos (mem_image_of_mem next hf)
  have restrict (g : Assignment I J → ℝ) :
      ∑ f ∈ F, p f * g f = ∑ f, p f * g f := by
    unfold F
    apply sum_filter_of_ne
    intro f _ hf
    exact lt_of_le_of_ne (hp.nonneg f) (fun eq => hf (by rw [← eq,zero_mul]))
  refine ⟨W,q,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hw
    exact (valid f hf).1
  · intro w _
    apply sum_nonneg
    intro f _
    split
    · exact hp.nonneg f
    · exact le_rfl
  · simpa only [mul_one,hp.mass] using
      (transfer (fun _ => 1)).trans (restrict (fun _ => 1))
  · intro z hz
    rw [transfer]
    have bound := hp.products z (fun j => hz j (mem_univ _))
    rw [← restrict (fun f => test z (occupied f))] at bound
    have eq : ∀ f ∈ F, ∀ j, (if j ∈ kept (next f) then (1:ℝ) else 0) = occupied f j := by
      intro f hf j
      simp [occupied,(valid f hf).2,Set.mem_range]
    apply le_trans _ (le_trans bound ?_)
    · exact le_of_eq (sum_congr rfl fun f hf =>
        congrArg (fun w => p f*w) (prod_congr rfl fun j _ => by rw [eq f hf j]))
    · exact le_of_eq (prod_congr rfl fun j _ => by rw [cols,mul_comm (z j)])

open TreeAudit.Potential in
/-- The transition law required by the A9 induction. No probabilistic
rounding hypothesis is supplied by the caller. Each positive-support
assignment may be mapped to any legal state with the indicated kept labels. -/
theorem toPotential (T : Finset τ) (due : τ → ℕ) (Q : ℕ → σ → τ → ℝ)
    (step : ℕ → σ → σ → Prop) (i : ℕ) (s : σ)
    (h : Feasible x) (next : Assignment I J → σ) (kept : σ → Finset J)
    (cap : I → J → ℝ) (V : τ → I → ℝ) (Z : τ → J → ℝ) (D : τ → ℝ)
    (preserve : ∀ f, Function.Injective f → (∀ a, 0 < x a.1 (f a)) →
      step i s (next f) ∧ kept (next f) = univ.image f)
    (bound : ∀ a y, x a y ≤ cap a y)
    (hD : ∀ b ∈ alive T due (i+1), 0 < D b)
    (pos : ∀ b ∈ alive T due (i+1), ∀ y, 0 ≤ Z b y)
    (source : ∀ b ∈ alive T due (i+1), Q i s b = (∏ a, (1 + V b a)) / D b)
    (target : ∀ b ∈ alive T due (i+1), ∀ w, step i s w →
      Q (i+1) w b = (∏ y ∈ kept w, (1+Z b y)) / D b)
    (row : ∀ b ∈ alive T due (i+1), ∀ a,
      (∏ y, (1+cap a y*Z b y)) ≤ 1+V b a) :
    TreeAudit.Potential.Law T due Q step i s := by
  obtain ⟨W,p,valid,hn,hw,hprod⟩ := push h next kept (step i s) preserve
  exact law_of_rounding univ univ W p kept x cap V Z D hn hw
    (fun w h _ => valid w h) (fun _ _ => subset_univ _)
    (fun a _ y _ => h.nonneg a y) (fun a _ y _ => bound a y)
    hD (fun b hb y _ => pos b hb y) source
    (fun b hb w h => target b hb w (valid w h)) (fun b hb a _ => row b hb a) hprod

open TreeAudit.Potential in
/-- Variant for dropped rows. The preceding potential need only dominate
the factor on the retained rows. This also permits an initial scalar bound. -/
theorem toPotential_le (T : Finset τ) (due : τ → ℕ) (Q : ℕ → σ → τ → ℝ)
    (step : ℕ → σ → σ → Prop) (i : ℕ) (s : σ)
    (h : Feasible x) (next : Assignment I J → σ) (kept : σ → Finset J)
    (cap : I → J → ℝ) (V : τ → I → ℝ) (Z : τ → J → ℝ) (D : τ → ℝ)
    (preserve : ∀ f, Function.Injective f → (∀ a, 0 < x a.1 (f a)) →
      step i s (next f) ∧ kept (next f) = univ.image f)
    (bound : ∀ a y, x a y ≤ cap a y)
    (hD : ∀ b ∈ alive T due (i+1), 0 < D b)
    (pos : ∀ b ∈ alive T due (i+1), ∀ y, 0 ≤ Z b y)
    (source : ∀ b ∈ alive T due (i+1), Q i s b ≥ (∏ a, (1 + V b a)) / D b)
    (target : ∀ b ∈ alive T due (i+1), ∀ w, step i s w →
      Q (i+1) w b ≤ (∏ y ∈ kept w, (1+Z b y)) / D b)
    (row : ∀ b ∈ alive T due (i+1), ∀ a,
      (∏ y, (1+cap a y*Z b y)) ≤ 1+V b a) :
    TreeAudit.Potential.Law T due Q step i s := by
  obtain ⟨W,p,valid,hn,hw,hprod⟩ := push h next kept (step i s) preserve
  refine ⟨W,p,hn,hw,fun w hh _ => valid w hh,?_⟩
  intro b hb
  refine le_trans ?_ (source b hb)
  refine le_trans ?_ (one_target univ univ W p kept x cap (V b) (Z b)
    (hD b hb) (fun _ _ => subset_univ _)
    (fun a _ y _ => h.nonneg a y) (fun a _ y _ => bound a y)
    (fun y _ => pos b hb y) (fun a _ => row b hb a)
    (hprod (Z b) (fun y _ => pos b hb y)))
  exact sum_le_sum fun w hh =>
    mul_le_mul_of_nonneg_left (target b hb w (valid w hh)) (hn w hh)

end
end TreeAudit.RoundingLaw

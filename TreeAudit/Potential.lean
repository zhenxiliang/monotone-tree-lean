import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A9: witness normalization, the shortage bound and the finite chain argument. -/

namespace TreeAudit.Potential

open Finset

variable {ι σ τ : Type*}

/-- A witness has signal at least B and each component lies in [0,c].
The normalized product is at least a/beta. -/
theorem witnessCharge (J : Finset σ) (signal : σ → ℝ) {u c B a beta : ℝ}
    (hu : 0 ≤ u) (hc : 0 < c) (ha : 0 < a) (hb : 0 < beta)
    (bounded : ∀ x ∈ J, 0 ≤ signal x ∧ signal x ≤ c)
    (hit : B ≤ ∑ x ∈ J, signal x) :
    a / beta ≤ (∏ x ∈ J, (1 + u * signal x)) /
      (beta / a * (1 + u * c) ^ (B / c)) := by
  have hbase : 1 ≤ 1 + u*c := le_add_of_nonneg_right (mul_nonneg hu hc.le)
  have hpos : 0 < 1 + u*c := lt_of_lt_of_le zero_lt_one hbase
  have hsum : B/c ≤ ∑ x ∈ J, signal x / c := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_le_mul_of_nonneg_right hit (inv_nonneg.mpr hc.le)
  apply (le_div_iff₀ (mul_pos (div_pos hb ha) (Real.rpow_pos_of_pos hpos _))).mpr
  rw [← mul_assoc, div_mul_div_cancel₀ hb.ne', div_self ha.ne', one_mul]
  refine (Real.rpow_le_rpow_of_exponent_le hbase hsum).trans ?_
  rw [Real.rpow_sum_of_pos hpos]
  apply prod_le_prod (fun _ _ => (Real.rpow_pos_of_pos hpos _).le)
  intro x hx
  obtain ⟨lo, hi⟩ := bounded x hx
  calc
    _ ≤ 1 + (signal x / c) * (u * c) :=
      rpow_one_add_le_one_add_mul_self
        (le_trans (neg_nonpos.mpr zero_le_one) (mul_nonneg hu hc.le))
        (div_nonneg lo hc.le) ((div_le_one hc).mpr hi)
    _ = _ := by field_simp; ring

/-- If beta = 1, any witness blocks the strict budget. For beta > 1,
each witness is charged for up to a(i) rows. A row may have multiple
witnesses because an upper bound on the cardinality of a union suffices. -/
theorem shortage [DecidableEq σ] (bad : Finset σ) (T : Finset ι)
    (rows : ι → Finset σ) (a : ι → ℕ) (Q : ι → ℝ) {beta : ℕ}
    (hb : 0 < beta) (cover : bad ⊆ T.biUnion rows)
    (cap : ∀ i ∈ T, beta = 1 ∨ (rows i).card ≤ a i)
    (pos : ∀ i ∈ T, 0 < a i) (nonneg : ∀ i ∈ T, 0 ≤ Q i)
    (charge : ∀ i ∈ T, (rows i).Nonempty → (a i : ℝ) / beta ≤ Q i)
    (budget : ∑ i ∈ T, Q i < 1) : bad.card < beta := by
  have hb' : (0 : ℝ) < beta := by exact_mod_cast hb
  have each (i : ι) (hi : i ∈ T) : ((rows i).card : ℝ) ≤ Q i * beta := by
    by_cases h : (rows i).Nonempty
    · have hw := (div_le_iff₀ hb').mp (charge i hi h)
      rcases cap i hi with h1 | hcap
      · rw [h1, Nat.cast_one, mul_one] at hw
        have hpos : (1 : ℝ) ≤ a i := by exact_mod_cast (show 1 ≤ a i from pos i hi)
        have hlow := (hpos.trans hw).trans (single_le_sum nonneg hi)
        exact False.elim ((not_le.mpr budget) hlow)
      · exact (Nat.cast_le.mpr hcap).trans hw
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
      exact mul_nonneg (nonneg i hi) hb'.le
  have card := (card_le_card cover).trans card_biUnion_le
  have h : (bad.card : ℝ) ≤ ↑(∑ i ∈ T, (rows i).card) := Nat.cast_le.mpr card
  rw [Nat.cast_sum] at h
  have k := h.trans (sum_le_sum each)
  rw [← sum_mul] at k
  have final := lt_of_le_of_lt k (mul_lt_mul_of_pos_right budget hb')
  rw [one_mul] at final
  exact_mod_cast final

/-- Targets that have not yet expired at the beginning of layer i. -/
def alive (T : Finset ι) (due : ι → ℕ) (i : ℕ) := T.filter fun b => i ≤ due b

/-- The sum of only those contributions expiring at the current layer. -/
def current (T : Finset ι) (due : ι → ℕ) (Q : ℕ → σ → ι → ℝ)
    (i : ℕ) (x : σ) : ℝ := ∑ b ∈ T.filter (fun b => due b = i), Q i x b

/-- Full remaining potential, including targets expiring at this layer. -/
def total (T : Finset ι) (due : ι → ℕ) (Q : ℕ → σ → ι → ℝ)
    (i : ℕ) (x : σ) : ℝ := ∑ b ∈ alive T due i, Q i x b

/-- At a fixed history the rounding may use any finitely supported law, with
a common support for all targets. Its positive-mass outcomes must be legal.
There are no independence assumptions on the different targets. -/
def Law (T : Finset ι) (due : ι → ℕ) (Q : ℕ → σ → ι → ℝ)
    (step : ℕ → σ → σ → Prop) (i : ℕ) (x : σ) : Prop :=
  ∃ (W : Finset σ) (p : σ → ℝ),
    (∀ y ∈ W, 0 ≤ p y) ∧ (∑ y ∈ W, p y) = 1 ∧
    (∀ y ∈ W, 0 < p y → step i x y) ∧
    ∀ b ∈ alive T due (i+1), (∑ y ∈ W, p y * Q (i+1) y b) ≤ Q i x b

variable {T : Finset ι} {due : ι → ℕ} {Q : ℕ → σ → ι → ℝ} {step : ℕ → σ → σ → Prop}
    {i : ℕ} {x : σ}

theorem current_le_total (nonneg : ∀ b ∈ alive T due i, 0 ≤ Q i x b) :
    current T due Q i x ≤ total T due Q i x := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun b hb _ => nonneg b hb)
  intro b hb
  obtain ⟨ht, he⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨ht, le_of_eq he.symm⟩

/-- One outcome with next total strictly below one, after dropping expired
targets. A zero weight cannot be the strict witness in the averaging step. -/
theorem successful_step (nonneg : ∀ b ∈ alive T due i, 0 ≤ Q i x b)
    (budget : total T due Q i x < 1) (law : Law T due Q step i x) :
    ∃ y, step i x y ∧ total T due Q (i+1) y < 1 := by
  obtain ⟨W, p, hp, hsum, legal, bound⟩ := law
  have expected : (∑ y ∈ W, p y * total T due Q (i+1) y) < ∑ y ∈ W, p y := by
    rw [hsum]
    apply lt_of_le_of_lt _ budget
    unfold total
    simp only [mul_sum]
    rw [sum_comm]
    refine (sum_le_sum bound).trans ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun b hb _ => nonneg b hb)
    intro b hb
    obtain ⟨ht, he⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨ht, le_trans (Nat.le_succ i) he⟩
  obtain ⟨y, hy, hlt⟩ := exists_lt_of_sum_lt expected
  have pos : 0 < p y := lt_of_le_of_ne (hp _ hy) (by
    intro h
    rw [← h, zero_mul] at hlt
    exact (lt_irrefl _ hlt))
  refine ⟨y, legal y hy pos, ?_⟩
  exact lt_of_mul_lt_mul_left (show p y * total T due Q (i+1) y < p y * 1 by
    rwa [mul_one]) pos.le

/-- A9. Each state may contain the entire history, including designated labels
and the repaired matching. A strict initial budget, an implication from
expiring targets to the local requirements, and a law for each permitted
transition give one complete chain satisfying every local requirement. -/
theorem chain_invariant (T : Finset ι) (due : ι → ℕ) (Q : ℕ → σ → ι → ℝ)
    (admissible ok : ℕ → σ → Prop) (step : ℕ → σ → σ → Prop)
    {start stop : ℕ} (initial : σ) (ord : start ≤ stop)
    (start_ok : admissible start initial)
    (init : total T due Q start initial < 1)
    (pos : ∀ i, start ≤ i → i ≤ stop → ∀ x, admissible i x → ∀ b ∈ alive T due i, 0 ≤ Q i x b)
    (force : ∀ i, start ≤ i → i ≤ stop → ∀ x, admissible i x → current T due Q i x < 1 → ok i x)
    (round : ∀ i, start ≤ i → i < stop → ∀ x, admissible i x → ok i x →
      Law T due Q (fun k a b => step k a b ∧ admissible (k+1) b) i x) :
    ∃ path : ℕ → σ, path start = initial ∧
      (∀ i, start ≤ i → i ≤ stop → admissible i (path i) ∧ ok i (path i) ∧ total T due Q i (path i) < 1) ∧
      ∀ i, start ≤ i → i < stop → step i (path i) (path (i+1)) := by
  have complete (last : ℕ) (left : start ≤ last) (right : last ≤ stop) :
      ∃ path : ℕ → σ, path start = initial ∧
        (∀ i, start ≤ i → i ≤ last → admissible i (path i) ∧ ok i (path i) ∧ total T due Q i (path i) < 1) ∧
        ∀ i, start ≤ i → i < last → step i (path i) (path (i+1)) := by
    induction last, left using Nat.le_induction with
    | base =>
      refine ⟨fun _ => initial, rfl, ?_, ?_⟩
      · intro i hi hj
        have eq := Nat.le_antisymm hj hi
        subst i
        exact ⟨start_ok, force _ le_rfl right _ start_ok (lt_of_le_of_lt
          (current_le_total (pos _ le_rfl right initial start_ok)) init), init⟩
      · intro i hi hj
        exact False.elim (Nat.not_lt_of_le hi hj)
    | succ last h ih =>
      obtain ⟨p, first, inv, trans⟩ := ih (le_trans (Nat.le_succ _) right)
      obtain ⟨active, valid, budget⟩ := inv last h le_rfl
      obtain ⟨y, ⟨sy, eligible⟩, small⟩ := successful_step
        (pos _ h (le_trans (Nat.le_succ _) right) (p last) active) budget
        (round _ h right _ active valid)
      let q : ℕ → σ := fun k => if k ≤ last then p k else y
      have same (k : ℕ) (hk : k ≤ last) : q k = p k := if_pos hk
      have last_eq : q (last+1) = y := if_neg (Nat.not_succ_le_self last)
      refine ⟨q, (same start h).trans first, ?_, ?_⟩
      · intro i hi hj
        rcases Nat.eq_or_lt_of_le hj with heq | hlt
        · subst i
          rw [last_eq]
          exact ⟨eligible, force _ hi right y eligible (lt_of_le_of_lt
            (current_le_total (pos _ hi right y eligible)) small), small⟩
        · have hle := Nat.le_of_lt_succ hlt
          rw [same i hle]
          exact inv i hi hle
      · intro i hi hj
        have hle := Nat.le_of_lt_succ hj
        rw [same i hle]
        rcases Nat.eq_or_lt_of_le hle with heq | hlt
        · subst i
          rw [last_eq]
          exact sy
        · rw [same (i+1) hlt]
          exact trans i hi hlt
  exact complete stop ord le_rfl

/-- The same argument when no separate history invariant is needed. -/
theorem chain (T : Finset ι) (due : ι → ℕ) (Q : ℕ → σ → ι → ℝ)
    (ok : ℕ → σ → Prop) (step : ℕ → σ → σ → Prop)
    {start stop : ℕ} (initial : σ) (ord : start ≤ stop)
    (init : total T due Q start initial < 1)
    (pos : ∀ i, start ≤ i → i ≤ stop → ∀ x, ∀ b ∈ alive T due i, 0 ≤ Q i x b)
    (force : ∀ i, start ≤ i → i ≤ stop → ∀ x, current T due Q i x < 1 → ok i x)
    (round : ∀ i, start ≤ i → i < stop → ∀ x, ok i x → Law T due Q step i x) :
    ∃ path : ℕ → σ, path start = initial ∧
      (∀ i, start ≤ i → i ≤ stop → ok i (path i) ∧ total T due Q i (path i) < 1) ∧
      ∀ i, start ≤ i → i < stop → step i (path i) (path (i+1)) := by
  have aux (k : ℕ) (h1 : start ≤ k) (h2 : k < stop) (y : σ) (_ : True) (hy : ok k y) :
      Law T due Q (fun i a b => step i a b ∧ True) k y := by
    obtain ⟨W,p,hp,hw,hs,hb⟩ := round k h1 h2 y hy
    exact ⟨W,p,hp,hw,fun a ha h => ⟨hs a ha h,trivial⟩,hb⟩
  obtain ⟨path, first, hv, hs⟩ := chain_invariant T due Q (fun _ _ => True) ok step
    initial ord trivial init (fun i hi hj y _ => pos i hi hj y)
    (fun i hi hj y _ => force i hi hj y) aux
  exact ⟨path, first, fun i hi hj => (hv i hi hj).2, hs⟩

section Products

variable {α γ : Type*}

/-- Nonnegative cross-terms may be added in each column. -/
theorem one_add_sum_le_product (A : Finset α) (f : α → ℝ) (hf : ∀ x ∈ A, 0 ≤ f x) :
    1 + ∑ x ∈ A, f x ≤ ∏ x ∈ A, (1 + f x) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h : ∀ x ∈ S, 0 ≤ f x := fun x hx => hf x (mem_insert_of_mem hx)
    have hp := hf a (mem_insert_self a S)
    rw [sum_insert ha, prod_insert ha]
    calc
      _ ≤ (1 + f a) * (1 + ∑ x ∈ S, f x) := by
        linarith only [mul_nonneg hp (sum_nonneg h)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih h) (add_nonneg zero_le_one hp)

/-- Rearrange the post-rounding column bound into the product of the A9
row bounds. A dropped row is included by giving its actual edges weight zero. -/
theorem columns_to_rows (rows : Finset α) (cols : Finset γ)
    (edge cap : α → γ → ℝ) (before : α → ℝ) (after : γ → ℝ)
    (nn : ∀ x ∈ rows, ∀ y ∈ cols, 0 ≤ edge x y)
    (bound : ∀ x ∈ rows, ∀ y ∈ cols, edge x y ≤ cap x y)
    (pos : ∀ y ∈ cols, 0 ≤ after y)
    (row : ∀ x ∈ rows, (∏ y ∈ cols, (1 + cap x y * after y)) ≤ 1 + before x) :
    (∏ y ∈ cols, (1 + (∑ x ∈ rows, edge x y) * after y)) ≤
      ∏ x ∈ rows, (1 + before x) := by
  have hg (x : α) (hx : x ∈ rows) (y : γ) (hy : y ∈ cols) : 0 ≤ cap x y :=
    (nn x hx y hy).trans (bound x hx y hy)
  calc
    _ ≤ ∏ y ∈ cols, ∏ x ∈ rows, (1 + cap x y * after y) := by
      apply prod_le_prod
      · intro y hy
        exact add_nonneg zero_le_one
          (mul_nonneg (sum_nonneg fun x hx => nn x hx y hy) (pos y hy))
      · intro y hy
        rw [sum_mul]
        apply le_trans _ (one_add_sum_le_product rows (fun x => cap x y * after y)
          (fun x hx => mul_nonneg (hg x hx y hy) (pos y hy)))
        exact add_le_add le_rfl (sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_right (bound x hx y hy) (pos y hy))
    _ = ∏ x ∈ rows, ∏ y ∈ cols, (1 + cap x y * after y) := prod_comm
    _ ≤ _ := prod_le_prod (fun x hx => prod_nonneg fun y hy =>
      add_nonneg zero_le_one (mul_nonneg (hg x hx y hy) (pos y hy))) row

/-- The normalized one-target inequality needed in Law. The next potential
is evaluated on the retained set, regardless of how the matching is repaired.
Only the indicated instance of the A5 product inequality is assumed. -/
theorem one_target [DecidableEq γ] (rows : Finset α) (cols : Finset γ)
    (W : Finset σ) (p : σ → ℝ) (kept : σ → Finset γ)
    (edge cap : α → γ → ℝ) (before : α → ℝ) (after : γ → ℝ)
    {D : ℝ} (hD : 0 < D) (hkept : ∀ w ∈ W, kept w ⊆ cols)
    (nn : ∀ x ∈ rows, ∀ y ∈ cols, 0 ≤ edge x y)
    (bound : ∀ x ∈ rows, ∀ y ∈ cols, edge x y ≤ cap x y)
    (pos : ∀ y ∈ cols, 0 ≤ after y)
    (row : ∀ x ∈ rows, (∏ y ∈ cols, (1 + cap x y * after y)) ≤ 1 + before x)
    (rounding : (∑ w ∈ W, p w *
        ∏ y ∈ cols, (1 + after y * (if y ∈ kept w then (1 : ℝ) else 0))) ≤
        ∏ y ∈ cols, (1 + (∑ x ∈ rows, edge x y) * after y)) :
    (∑ w ∈ W, p w * ((∏ y ∈ kept w, (1 + after y)) / D)) ≤
      (∏ x ∈ rows, (1 + before x)) / D := by
  have product_eq (w : σ) (hw : w ∈ W) :
      (∏ y ∈ kept w, (1 + after y)) =
      ∏ y ∈ cols, (1 + after y * (if y ∈ kept w then (1 : ℝ) else 0)) := by
    calc
      _ = ∏ y ∈ cols, if y ∈ kept w then 1 + after y else 1 := by
        rw [prod_ite_mem, inter_eq_right.mpr (hkept w hw)]
      _ = _ := by
        refine prod_congr rfl fun y _ => ?_
        by_cases h : y ∈ kept w <;> simp [h]
  calc
    _ = (∑ w ∈ W, p w *
        ∏ y ∈ cols, (1 + after y * (if y ∈ kept w then (1 : ℝ) else 0))) / D := by
      simp only [div_eq_mul_inv, ← mul_assoc, sum_mul]
      exact sum_congr rfl fun w hw => by rw [product_eq w hw]
    _ ≤ _ := div_le_div_of_nonneg_right (rounding.trans
      (columns_to_rows rows cols edge cap before after nn bound pos row)) hD.le

/-- Construct the common finite transition law for the chain lemma. All
per-target tests must refer to the *same* distribution p and retained sets.
The after-equality is exactly where using retained rather than repaired labels
becomes essential. -/
theorem law_of_rounding [DecidableEq γ] (rows : Finset α) (cols : Finset γ)
    (W : Finset σ) (p : σ → ℝ) (kept : σ → Finset γ)
    (edge cap : α → γ → ℝ) (V : ι → α → ℝ) (Z : ι → γ → ℝ) (D : ι → ℝ)
    (hp : ∀ w ∈ W, 0 ≤ p w) (hw : ∑ w ∈ W, p w = 1)
    (legal : ∀ w ∈ W, 0 < p w → step i x w) (hkept : ∀ w ∈ W, kept w ⊆ cols)
    (nn : ∀ a ∈ rows, ∀ y ∈ cols, 0 ≤ edge a y)
    (bound : ∀ a ∈ rows, ∀ y ∈ cols, edge a y ≤ cap a y)
    (hD : ∀ b ∈ alive T due (i+1), 0 < D b)
    (pos : ∀ b ∈ alive T due (i+1), ∀ y ∈ cols, 0 ≤ Z b y)
    (source : ∀ b ∈ alive T due (i+1), Q i x b = (∏ a ∈ rows, (1 + V b a)) / D b)
    (target : ∀ b ∈ alive T due (i+1), ∀ w ∈ W,
      Q (i+1) w b = (∏ y ∈ kept w, (1 + Z b y)) / D b)
    (row : ∀ b ∈ alive T due (i+1), ∀ a ∈ rows,
      (∏ y ∈ cols, (1 + cap a y * Z b y)) ≤ 1 + V b a)
    (rounding : ∀ z : γ → ℝ, (∀ y ∈ cols, 0 ≤ z y) →
      (∑ w ∈ W, p w *
        ∏ y ∈ cols, (1 + z y * (if y ∈ kept w then (1 : ℝ) else 0))) ≤
        ∏ y ∈ cols, (1 + (∑ a ∈ rows, edge a y) * z y)) :
    Law T due Q step i x := by
  refine ⟨W, p, hp, hw, legal, ?_⟩
  intro b hb
  rw [source b hb]
  refine le_trans ?_ (one_target rows cols W p kept edge cap (V b) (Z b)
    (hD b hb) hkept nn bound (pos b hb) (row b hb) (rounding (Z b) (pos b hb)))
  exact le_of_eq (sum_congr rfl fun w hw' => by rw [target b hb w hw'])

end Products

end TreeAudit.Potential

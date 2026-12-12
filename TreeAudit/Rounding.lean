import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A5: deterministic rounding of the combined product objective.
A signed transfer is defined by linear equations. This avoids choosing
a simple path explicitly. -/

namespace TreeAudit.Rounding
open Finset
open scoped Classical
noncomputable section

variable {I J τ : Type*} [Fintype I] [Fintype J]

def cols (x : I → J → ℝ) (j : J) : ℝ := ∑ i, x i j

structure Feasible (x : I → J → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ x i j
  rows : ∀ i, (∑ j, x i j) = 2
  cap : ∀ j, cols x j ≤ 1

def score (T : Finset τ) (c : τ → ℝ) (z : τ → J → ℝ) (y : J → ℝ) : ℝ :=
  ∑ k ∈ T, c k * ∏ j, (1 + z k j * y j)

def supported (x x' : I → J → ℝ) : Prop := ∀ i j, x i j = 0 → x' i j = 0

def unit (a j : J) : ℝ := if j = a then 1 else 0

structure Transfer (x : I → J → ℝ) (a b : J) (D : I → J → ℝ) : Prop where
  rows : ∀ i, (∑ j, D i j) = 0
  flux : ∀ j, cols D j = unit a j - unit b j
  same : supported x D

def reachable (x : I → J → ℝ) (a b : J) : Prop := ∃ D, Transfer x a b D

variable {x D : I → J → ℝ} {a b : J}

theorem Feasible.lower (h : Feasible x) (j : J) : 0 ≤ cols x j :=
  sum_nonneg fun i _ => h.nonneg i j

theorem Transfer.neg (h : Transfer x a b D) : Transfer x b a (fun i j => -D i j) := by
  constructor
  · intro i; simp only [sum_neg_distrib,h.rows,neg_zero]
  · intro j; simp only [cols,sum_neg_distrib]; rw [← cols,h.flux]; ring
  · intro i j hj; simp [h.same i j hj]

theorem reflex (x : I → J → ℝ) (a : J) : reachable x a a := by
  refine ⟨fun _ _ => 0, ?_⟩
  constructor
  · simp
  · simp [cols]
  · exact fun _ _ _ => rfl

theorem move (h : reachable x a b) (i : I) {p : J}
    (hb : x i b ≠ 0) (hp : x i p ≠ 0) : reachable x a p := by
  obtain ⟨D,hD⟩ := h
  let E := fun k j => if k = i then unit b j - unit p j else 0
  have he (k : I) : ∑ j, E k j = 0 := by
    by_cases hki : k = i
    · simp [E,hki,sum_sub_distrib,unit]
    · simp [E,hki]
  refine ⟨fun k j => D k j + E k j, ?_⟩
  constructor
  · intro k; rw [sum_add_distrib,hD.rows,he,add_zero]
  · intro j
    rw [cols,sum_add_distrib,← cols,hD.flux]
    simp [E]
  · intro k j hx
    dsimp only
    rw [hD.same k j hx,zero_add]
    by_cases hki : k = i
    · subst k
      have hjb : j ≠ b := fun h => hb (h ▸ hx)
      have hjp : j ≠ p := fun h => hp (h ▸ hx)
      simp [E,unit,hjb,hjp]
    · simp [E,hki]

theorem component_integral (h : Feasible x) (a : J) :
    ∃ m : ℕ, ∑ j ∈ univ.filter (reachable x a), cols x j = (m : ℝ) := by
  let S := univ.filter (reachable x a)
  let P := fun i => ∃ b ∈ S, x i b ≠ 0
  have row (i : I) : ∑ j ∈ S, x i j = if P i then 2 else 0 := by
    by_cases hi : P i
    · rw [if_pos hi, ← h.rows i]
      obtain ⟨b,hb,hbi⟩ := hi
      unfold S
      apply sum_filter_of_ne
      intro j _ hj
      exact move (mem_filter.mp hb).2 i hbi hj
    · rw [if_neg hi]
      exact sum_eq_zero fun j hj => by_contra fun hn => hi ⟨j,hj,hn⟩
  refine ⟨(univ.filter P).card * 2, ?_⟩
  change ∑ j ∈ S, cols x j = _
  unfold cols
  rw [sum_comm]
  simp_rw [row]
  rw [← sum_filter]
  simp

theorem another (h : Feasible x) (ha : 0 < cols x a ∧ cols x a < 1) :
    ∃ b, b ≠ a ∧ 0 < cols x b ∧ cols x b < 1 ∧ reachable x a b := by
  by_contra contra
  let S := univ.filter (reachable x a)
  have hh : a ∈ S := mem_filter.mpr ⟨mem_univ _,reflex x a⟩
  let U := (S.erase a).filter (fun j => cols x j ≠ 0)
  have eqU : ∑ j ∈ U, cols x j = (U.card : ℝ) := by
    calc
      _ = ∑ _j ∈ U, (1 : ℝ) := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨he,hn⟩ := mem_filter.mp hj
        obtain ⟨hne,hjS⟩ := mem_erase.mp he
        exact (h.cap j).eq_of_not_lt (fun lt => contra ⟨j,hne,
          lt_of_le_of_ne (h.lower j) (Ne.symm hn),lt,(mem_filter.mp hjS).2⟩)
      _ = _ := by simp
  have rest : ∑ j ∈ S.erase a, cols x j = (U.card : ℝ) :=
    (sum_filter_of_ne (p := fun j => cols x j ≠ 0) (fun _ _ h => h)).symm.trans eqU
  obtain ⟨m,hm⟩ := component_integral h a
  change ∑ j ∈ S, cols x j = (m : ℝ) at hm
  rw [sum_erase_eq_sub hh,hm] at rest
  have lo : U.card < m := by exact_mod_cast (show (U.card : ℝ) < (m : ℝ) by linarith)
  have hi : m < U.card+1 := by exact_mod_cast (show (m : ℝ) < (U.card : ℝ)+1 by linarith)
  omega


def shifted (x D : I → J → ℝ) (t : ℝ) (i : I) (j : J) := x i j + t*D i j
def present (x : I → J → ℝ) : Finset (I × J) :=
  univ.filter (fun p => x p.1 p.2 ≠ 0)
def loose (x : I → J → ℝ) : Finset J :=
  univ.filter (fun j => cols x j ≠ 1)
def rank (x : I → J → ℝ) := (present x).card + (loose x).card

theorem flux_shift (hD : Transfer x a b D) (t : ℝ) (j : J) :
    cols (shifted x D t) j = cols x j + t*(unit a j - unit b j) := by
  simp only [cols,shifted,sum_add_distrib,← mul_sum]
  rw [← cols, ← cols, hD.flux]

theorem rank_decrease {y : I → J → ℝ} (hs : supported x y)
    (hfull : ∀ j, cols x j = 1 → cols y j = 1)
    (hit : (∃ a, cols x a ≠ 1 ∧ cols y a = 1) ∨
      ∃ i j, x i j ≠ 0 ∧ y i j = 0) :
    rank y < rank x := by
  have pp : present y ⊆ present x := by
    intro p hp
    simp only [present,mem_filter,mem_univ,true_and] at *
    exact fun hz => hp (hs _ _ hz)
  have ll : loose y ⊆ loose x := by
    intro j hj
    simp only [loose,mem_filter,mem_univ,true_and] at *
    exact fun hz => hj (hfull _ hz)
  unfold rank
  rcases hit with ⟨a,h1,h2⟩|⟨i,j,h1,h2⟩
  · have strict : loose y ⊂ loose x := by
      refine ⟨ll,fun h => ?_⟩
      have bad := h (show a ∈ loose x by simp [loose,h1])
      simp [loose,h2] at bad
    exact Nat.add_lt_add_of_le_of_lt (card_le_card pp) (card_lt_card strict)
  · have strict : present y ⊂ present x := by
      refine ⟨pp,fun h => ?_⟩
      have bad := h (show (i,j) ∈ present x by simp [present,h1])
      simp [present,h2] at bad
    exact Nat.add_lt_add_of_lt_of_le (card_lt_card strict) (card_le_card ll)

/-- Move as far as feasible in the prescribed direction. At least one
positive entry disappears or the receiving column fills. -/
theorem endpoint (h : Feasible x) (hD : Transfer x a b D) (hne : b ≠ a)
    (ha : cols x a < 1) (hb : cols x b < 1) :
    ∃ t : ℝ, 0 < t ∧ Feasible (shifted x D t) ∧ supported x (shifted x D t) ∧
      rank (shifted x D t) < rank x := by
  let E : Finset (I × J) := univ.filter (fun p => D p.1 p.2 < 0)
  let q := fun p : I × J => x p.1 p.2 / (-D p.1 p.2)
  let L := insert (1-cols x a) (E.image q)
  have ne : L.Nonempty := ⟨_,mem_insert_self _ _⟩
  let t := L.min' ne
  have ht : t ∈ L := min'_mem _ _
  have htbound : t ≤ 1-cols x a := min'_le L _ (mem_insert_self _ _)
  have hpos : 0 < t := by
    rcases mem_insert.mp ht with e|e
    · rw [e]; exact sub_pos.mpr ha
    · obtain ⟨p,hp,he⟩ := mem_image.mp e
      have hd : D p.1 p.2 < 0 := (mem_filter.mp hp).2
      have hp0 : x p.1 p.2 ≠ 0 := fun hz => hd.ne (hD.same _ _ hz)
      rw [← he]
      exact div_pos (lt_of_le_of_ne (h.nonneg _ _) hp0.symm) (neg_pos.mpr hd)
  have hs : supported x (shifted x D t) := by
    intro i j hz
    simp [shifted,hz,hD.same i j hz]
  refine ⟨t,hpos,?_,hs,rank_decrease hs ?_ ?_⟩
  · constructor
    · intro i j
      unfold shifted
      by_cases hn : D i j < 0
      · have he : (i,j) ∈ E := mem_filter.mpr ⟨mem_univ _,hn⟩
        have hg : t ≤ x i j / (-D i j) :=
          min'_le L _ (mem_insert_of_mem (mem_image.mpr ⟨(i,j),he,rfl⟩))
        have hm := (le_div_iff₀ (neg_pos.mpr hn)).mp hg
        linarith only [hm]
      · exact add_nonneg (h.nonneg i j) (mul_nonneg hpos.le (not_lt.mp hn))
    · intro i
      simp only [shifted,sum_add_distrib,← mul_sum,h.rows,hD.rows,mul_zero,add_zero]
    · intro j
      rw [flux_shift hD]
      by_cases e : j = a
      · subst j; simp [unit,Ne.symm hne]; linarith
      by_cases f : j = b
      · subst j; simp [unit,hne]; linarith
      · simpa [unit,e,f] using h.cap j
  · intro j hj
    have e : j ≠ a := by rintro rfl; exact ha.ne hj
    have f : j ≠ b := by rintro rfl; exact hb.ne hj
    rw [flux_shift hD]
    simp [unit,e,f,hj]
  · rcases mem_insert.mp ht with e|e
    · left
      refine ⟨a,ha.ne,?_⟩
      rw [flux_shift hD,e]
      simp [unit,Ne.symm hne]
    · right
      obtain ⟨p,hp,he⟩ := mem_image.mp e
      have hd : D p.1 p.2 < 0 := (mem_filter.mp hp).2
      have hp0 : x p.1 p.2 ≠ 0 := fun hz => hd.ne (hD.same _ _ hz)
      refine ⟨p.1,p.2,hp0,?_⟩
      have eq : x p.1 p.2 / (-D p.1 p.2) = t := he
      have hh := (div_eq_iff (neg_ne_zero.mpr hd.ne)).mp eq
      unfold shifted
      linarith only [hh]


/-- Isolate the only two varying factors in a product term. -/
theorem factor_pair (hne : b ≠ a) (z y : J → ℝ) :
    ∏ j, (1 + z j * y j) =
      (1 + z a * y a)*(1+z b*y b)*
      ∏ j ∈ ((univ.erase a).erase b), (1+z j*y j) := by
  rw [← mul_prod_erase _ _ (mem_univ a)]
  rw [← mul_prod_erase _ _ (mem_erase.mpr ⟨hne,mem_univ b⟩)]
  rw [mul_assoc]

/-- Sign of the mixed coefficient controls the two-coordinate move. -/
theorem concave (z y p q : J → ℝ) (hz : ∀ j, 0 ≤ z j) (hy : ∀ j, 0 ≤ y j)
    (hne : b ≠ a) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hp : ∀ j, p j = y j + t*(unit a j-unit b j))
    (hq : ∀ j, q j = y j + u*(unit b j-unit a j)) :
    u*(∏ j, (1+z j*p j)) + t*(∏ j, (1+z j*q j)) ≤
      (u+t)*(∏ j, (1+z j*y j)) := by
  let S := (univ.erase a).erase b
  let r := ∏ j ∈ S, (1+z j*y j)
  have hr : 0 ≤ r := prod_nonneg fun j _ => add_nonneg zero_le_one (mul_nonneg (hz j) (hy j))
  have hpr : ∏ j ∈ S, (1+z j*p j) = r := by
    apply prod_congr rfl
    intro j hj
    obtain ⟨hjb,hja⟩ := mem_erase.mp hj
    simp [hp,unit,hjb,(mem_erase.mp hja).1]
  have hqr : ∏ j ∈ S, (1+z j*q j) = r := by
    apply prod_congr rfl
    intro j hj
    obtain ⟨hjb,hja⟩ := mem_erase.mp hj
    simp [hq,unit,hjb,(mem_erase.mp hja).1]
  rw [factor_pair hne z p, factor_pair hne z q, factor_pair hne z y, hpr,hqr]
  change _ ≤ (u+t)*((1+z a*y a)*(1+z b*y b)*r)
  have hpos := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    hu.le ht.le) (add_nonneg hu.le ht.le)) (hz a)) (hz b)) hr
  simp only [hp,hq,unit,if_true,if_neg hne,if_neg (Ne.symm hne)]
  linarith only [hpos]

theorem choose_sign (T : Finset τ) (c : τ → ℝ) (z : τ → J → ℝ)
    (hc : ∀ k ∈ T, 0 ≤ c k) (hz : ∀ k ∈ T, ∀ j, 0 ≤ z k j)
    (y p q : J → ℝ) (hy : ∀ j, 0 ≤ y j) (hne : b ≠ a)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hp : ∀ j, p j = y j + t*(unit a j-unit b j))
    (hq : ∀ j, q j = y j + u*(unit b j-unit a j)) :
    score T c z p ≤ score T c z y ∨ score T c z q ≤ score T c z y := by
  have avg : u*score T c z p + t*score T c z q ≤ (u+t)*score T c z y := by
    unfold score
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k hk
    have h := mul_le_mul_of_nonneg_left
      (concave (z k) y p q (hz k hk) hy hne ht hu hp hq) (hc k hk)
    linarith only [h]
  by_cases h : score T c z p ≤ score T c z y
  · exact Or.inl h
  right
  by_contra hn
  have pbad := mul_lt_mul_of_pos_left (not_le.mp h) hu
  have qbad := mul_lt_mul_of_pos_left (not_le.mp hn) ht
  linarith only [pbad,qbad,avg]

/-- Eliminate fractional columns while preserving every initially forbidden
edge and not increasing the selected finite objective. -/
theorem small_score (T : Finset τ) (c : τ → ℝ) (z : τ → J → ℝ)
    (h : Feasible x) (hc : ∀ k ∈ T, 0 ≤ c k) (hz : ∀ k ∈ T, ∀ j, 0 ≤ z k j) :
    ∃ y, Feasible y ∧ supported x y ∧ (∀ j, cols y j = 0 ∨ cols y j = 1) ∧
      score T c z (cols y) ≤ score T c z (cols x) := by
  induction r : rank x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hi : ∀ j, cols x j = 0 ∨ cols x j = 1
    · exact ⟨x,h,fun _ _ a => a,hi,le_rfl⟩
    push_neg at hi
    obtain ⟨a,ha0,ha1⟩ := hi
    have ha : 0 < cols x a ∧ cols x a < 1 :=
      ⟨lt_of_le_of_ne (h.lower a) ha0.symm,lt_of_le_of_ne (h.cap a) ha1⟩
    obtain ⟨b,hne,_,hb,D,hD⟩ := another h ha
    obtain ⟨t,ht,pt,ps,pr⟩ := endpoint h hD hne ha.2 hb
    obtain ⟨u,hu,qt,qs,qr⟩ := endpoint h hD.neg hne.symm hb ha.2
    have descend : ∃ w, Feasible w ∧ supported x w ∧ rank w < n ∧
        score T c z (cols w) ≤ score T c z (cols x) := by
      rw [← r]
      rcases choose_sign T c z hc hz _ _ _ h.lower hne ht hu
        (flux_shift hD t) (flux_shift hD.neg u) with l|l
      · exact ⟨_,pt,ps,pr,l⟩
      · exact ⟨_,qt,qs,qr,l⟩
    obtain ⟨w,hw,hs,hd,hl⟩ := descend
    obtain ⟨y,hy,sy,iy,ly⟩ := ih _ hd hw rfl
    exact ⟨y,hy,fun i j h0 => sy i j (hs i j h0),iy,ly.trans hl⟩
end
end TreeAudit.Rounding

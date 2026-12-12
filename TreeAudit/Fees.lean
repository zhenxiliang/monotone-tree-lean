import TreeAudit.Watch

/-! Normalized witness payments and the simultaneous matching barrier. -/
namespace TreeAudit.Route
open Finset Assemble Incidence Chain Reduction Potential Candidate
noncomputable section
open scoped Classical

variable {n t : ℕ} {p : Plan n} {H : Cube n → ℝ} {F G : Family n}

def places (t beta l : ℕ) : ℕ := if l=1 ∧ beta ≠ 1 then t+1 else 1

def limitWeight (s : Rule) (g l : ℕ) : ℝ := if 2 ≤ l then s.ceiling g else 1

def quota (s : Rule) (g l : ℕ) : ℝ :=
  if l=1 then ((⌊s.demand g 1 / s.ceiling g⌋₊:ℕ):ℝ)+1
  else (l:ℝ)*(s.demand g l - s.ceiling g)

def price (s : Rule) (g t beta l : ℕ) (u : ℝ) : ℝ :=
  let c := limitWeight s g l
  (beta:ℝ) / places t beta l * (1+u*c)^(quota s g l / c)

/-- These are plain scalar inequalities on a list of moment and denominator
parameters per layer and length. There are no row or family quantifiers. -/
structure Fees (p : Plan n) where
  moment : ℕ → ℕ → ℝ
  divisor : ℕ → ℕ → ℝ
  amount : ∀ t, p.start ≤ t → t ≤ p.stop → ∀ l ∈ lengths p t, 0 < moment t l
  positive : ∀ t, p.start ≤ t → t ≤ p.stop → ∀ l ∈ lengths p t, 0 < divisor t l
  witness : ∀ t, p.start ≤ t → t < p.stop → ∀ l ∈ lengths p t, 0 < l →
    divisor t l ≤ price (p.rule t) (n-t) t (p.beta t) l (moment t l)
  shadow : ∀ t, p.start ≤ t → t ≤ p.stop → p.repair t=true →
      ∀ x, Eligible n t (decide (t=p.stop)) x →
        ((p.lost t):ℝ)+1 ≤ cutoff (decide (t=p.stop)) x (n-t) ∧
        divisor t 0 ≤ value (n-t) (p.lost t) (moment t 0) (decide (t=p.stop)) x

namespace Tag
variable {b : Tag n}

theorem length_mem (h : b ∈ targets p) : b.length ∈ lengths p b.due := by
  obtain ⟨lo,hi,hb⟩ := valid_tag h
  cases b with
  | hall C =>
    change p.repair C.card = true at hb
    simp [length,due,lengths,hb]
  | single S =>
    obtain ⟨_,hs,hs1,hs2⟩ := hb
    apply mem_union_right
    rw [if_pos hs]
    exact mem_Icc.mpr ⟨(Nat.floor_lt (p.rule _).slack_nn).mpr (by simpa [length] using hs1),hs2⟩
  | group C T =>
    obtain ⟨hs,_,hs1,hs2,_⟩ := hb
    apply mem_union_right
    rw [if_pos hs]
    exact mem_Icc.mpr ⟨(Nat.floor_lt (p.rule _).slack_nn).mpr hs1,hs2⟩

theorem pos_mult (h : b ∈ targets p) (beta : ℕ) : 0 < b.multiplicity beta := by
  have v := (valid_tag h).2.2
  cases b with
  | single S => rw [multiplicity];split <;> [decide;exact v.1]
  | group _ _ => exact Nat.zero_lt_one
  | hall _ => exact Nat.zero_lt_one

theorem local_info (h : b ∈ today p t) {A : Cube n}
    (K : Kernel (p.rule t) H t) (hA : A.card=t) (hl : 0 < b.length) :
    b.multiplicity (p.beta t) = places t (p.beta t) b.length ∧
    b.barrier (p.rule t) (n-t) = quota (p.rule t) (n-t) b.length ∧
    (0 < limitWeight (p.rule t) (n-t) b.length) ∧
    0 ≤ b.signal H A ∧ b.signal H A ≤ limitWeight (p.rule t) (n-t) b.length := by
  obtain ⟨h',e⟩ := mem_filter.mp h
  have hv := (valid_tag h').2.2
  cases b with
  | hall _ => exact False.elim ((Nat.lt_irrefl 0) hl)
  | single S =>
    have hsz : 0 < S.card := hv.1
    have eq : S.card = t+1 := by simp only [due] at e;omega
    by_cases m : p.beta t=1 <;>
      simp [multiplicity,places,length,eq,barrier,quota,limitWeight,signal,m] <;>
      split <;> simp
  | group C T =>
    have many : 2 ≤ T.card := hv.2.1
    simpa only [multiplicity,places,length,if_neg (show ¬(T.card=1 ∧ p.beta t≠1) by omega),
      barrier,quota,if_neg (show T.card≠1 by omega),limitWeight,if_pos many,true_and] using
      And.intro ((p.rule t).ceiling_pos (Nat.sub_pos_of_lt K.lt))
        (K.group_bounds hA (C:=C) (T:=T) hv.2.2.2.2)

end Tag

namespace Fees
variable (f : Fees p)

def U (b : Tag n) := f.moment b.due b.length
def D (b : Tag n) := f.divisor b.due b.length

theorem pos_U {b : Tag n} (hb : b ∈ targets p) : 0 < f.U b :=
  f.amount _ (valid_tag hb).1 (valid_tag hb).2.1 _ (Tag.length_mem hb)
theorem pos_D {b : Tag n} (hb : b ∈ targets p) : 0 < f.D b :=
  f.positive _ (valid_tag hb).1 (valid_tag hb).2.1 _ (Tag.length_mem hb)

def expiring (H : Cube n → ℝ) (G : Family n) (b : Tag n) :=
  (∏ A ∈ G, (1 + f.U b * b.signal H A)) / f.D b

theorem payment (lo : p.start ≤ t) (hi : t < p.stop) (K : Kernel (p.rule t) H t)
    (layer : ∀ A ∈ G, A.card=t) {b : Tag n} (hb : b ∈ today p t)
    (cover : (b.owners (p.rule t) (n-t) H F G).Nonempty) :
    ((b.multiplicity (p.beta t)):ℝ)/(p.beta t) ≤ f.expiring H G b := by
  obtain ⟨h',eq⟩ := mem_filter.mp hb
  unfold Tag.owners at cover
  split at cover
  case isFalse => simp at cover
  rename_i hits
  obtain ⟨a,ha⟩ := cover
  have own := (mem_filter.mp ha).2
  have markedRow : ∃ A : Cube n, A.card=t := by
    obtain ⟨S,_,q⟩ := exists_subsuperset_card_eq (empty_subset (univ : Cube n))
      (show (∅ : Cube n).card ≤ t by simp)
      (by rw [card_univ,Fintype.card_fin];exact K.lt.le)
    exact ⟨S,q.2⟩
  obtain ⟨A,hA⟩ := markedRow
  have hl : 0 < b.length := by
    have hv := (valid_tag h').2.2
    cases b with
    | hall _ => exact False.elim own
    | single _ => exact Nat.zero_lt_one
    | group _ _ => exact lt_of_lt_of_le (by decide : 0 < 2) hv.2.1
  obtain ⟨mult,bar,hc,_⟩ := Tag.local_info hb K hA hl
  have hlen := Tag.length_mem h'
  rw [eq] at hlen
  have div := f.witness _ lo hi _ hlen hl
  have priceBound : f.D b ≤ (p.beta t : ℝ) / (b.multiplicity (p.beta t):ℝ) *
      (1+f.U b*limitWeight (p.rule t) (n-t) b.length) ^
        (quota (p.rule t) (n-t) b.length / limitWeight (p.rule t) (n-t) b.length) := by
    simpa only [D,U,eq,mult,price] using div
  have enough : quota (p.rule t) (n-t) b.length ≤ ∑ A ∈ G, b.signal H A := bar ▸ hits
  have pos := f.pos_U h'
  have all := fun a ha => (Tag.local_info hb K (layer a ha) hl).2.2.2
  refine (witnessCharge G (b.signal H) pos.le hc
    (Nat.cast_pos.mpr (Tag.pos_mult h' (p.beta t)))
    (Nat.cast_pos.mpr (p.counts t lo hi).1) all enough).trans ?_
  apply div_le_div_of_nonneg_left _ (f.pos_D h') priceBound
  exact prod_nonneg fun x hx => add_nonneg zero_le_one (mul_nonneg pos.le (all x hx).1)

end Fees
end
end TreeAudit.Route

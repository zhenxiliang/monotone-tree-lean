import TreeAudit.HallFixed

open Finset hiding val
open TreeAudit.Route TreeAudit.PsiFixed
namespace TreeAudit.PlanFixed
/-- A certificate supplied by natural data alone. Moment, gain, mass,
    rate are all scaled by Q. Local slack is scaled by 10000. -/
structure Program where
  n : ℕ
  start : ℕ
  stop : ℕ
  ell : ℕ
  Q : ℕ
  slack : ℕ → ℕ
  last : ℕ → ℕ
  beta : ℕ → ℕ
  lost : ℕ → ℕ
  repair : ℕ → Bool
  moment : ℕ → ℕ → ℕ
  gain : ℕ → ℕ → ℕ
  mass : ℕ → ℕ → ℕ
  rate : ℕ → ℕ → ℕ

namespace Program
variable (p : Program)
def roomN (t : ℕ) := (p.n-t)*(p.n-p.stop) + p.ell*(p.stop-t)
def roomD := p.n-p.stop+p.ell

def layerOK (t : ℕ) : Bool :=
  if t < p.start then true else decide (
  p.slack t * p.roomD < p.roomN t * 10000 ∧
  0 < p.beta t ∧
  2*(p.lost t+p.beta t-1) ≤ p.lost (t+1) ∧
  (p.repair t = false → p.lost t = 0 ∧ p.beta t = 1) ∧
  p.last t ≤ p.n-t ∧
  ((p.slack t=0 ∧ 2*(t+1)*p.roomD ≤ p.roomN t) ∨ p.slack t < p.last t * 10000))

def planOK : Bool := decide (0 < p.Q ∧ p.start ≤ p.stop ∧ 2 ≤ p.n-p.stop ∧
    p.lost p.start=0 ∧ p.repair p.stop=true) && HallFixed.all p.layerOK p.stop

def marked (t l : ℕ) : Bool :=
  if l=0 then p.repair t else
    decide (t<p.stop ∧ p.slack t < l * 10000 ∧ l ≤ p.last t)

/-- Computable enumeration including the terminal Hall target. -/
def each (test : ℕ → ℕ → Bool) : Bool :=
  HallFixed.all (fun t => if t<p.start then true else
    HallFixed.all (fun l => if p.marked t l then test t l else true) (p.last t + 1)) (p.stop+1)

def population (t l : ℕ) : ℕ :=
  if l=0 then HallFixed.bin p.n t else if l=1 then HallFixed.bin p.n (t+1)
  else HallFixed.bin p.n t * HallFixed.bin (p.n-t) l

noncomputable section
variable {p : Program}
theorem header (ok : p.planOK=true) :
    0 < p.Q ∧ p.start ≤ p.stop ∧ 2 ≤ p.n-p.stop ∧
    p.lost p.start=0 ∧ p.repair p.stop=true := by
  unfold planOK at ok
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1

theorem layer (ok : p.planOK=true) (t : ℕ) (hl : p.start ≤ t) (ht : t<p.stop) :
    p.slack t * p.roomD < p.roomN t * 10000 ∧
    0 < p.beta t ∧ 2*(p.lost t+p.beta t-1) ≤ p.lost (t+1) ∧
    (p.repair t = false → p.lost t = 0 ∧ p.beta t = 1) ∧
    p.last t ≤ p.n-t ∧
    ((p.slack t=0 ∧ 2*(t+1)*p.roomD ≤ p.roomN t) ∨ p.slack t < p.last t * 10000) := by
  unfold planOK at ok
  have h := HallFixed.all_spec _ _ ((Bool.and_eq_true _ _).mp ok).2 t ht
  rw [layerOK,if_neg (not_lt.mpr hl)] at h
  exact of_decide_eq_true h

theorem roomD_pos (ok : p.planOK=true) : 0 < p.roomD := by
  have := (header ok).2.2.1
  unfold roomD
  omega

theorem roomN_pos (ok : p.planOK=true) {t : ℕ} (hl : p.start ≤ t) (ht : t<p.stop) :
    0 < p.roomN t := by
  have := (layer ok t hl ht).1
  omega

theorem room_exact (ok : p.planOK=true) {t : ℕ} (ht : t ≤ p.stop) :
    (p.roomN t:ℝ)/p.roomD = ((p.n-t:ℕ):ℝ) -
      (p.ell:ℝ)*((p.n-p.stop:ℕ):ℝ)/(((p.n-p.stop:ℕ):ℝ)+p.ell) := by
  have hx := (header ok).2.2.1
  have hd : 0 < ((p.n-p.stop:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : ((p.n-t:ℕ):ℝ) = ((p.n-p.stop:ℕ):ℝ)+((p.stop-t:ℕ):ℝ) := by
    exact_mod_cast (show p.n-t = p.n-p.stop+(p.stop-t) by omega)
  unfold roomN roomD
  push_cast only [Nat.cast_add,Nat.cast_mul]
  rw [hh]
  field_simp
  ring

def rule (ok : p.planOK=true) (t : ℕ) : Rule :=
  if ht : p.start ≤ t ∧ t < p.stop then
    { room := (p.roomN t:ℝ)/p.roomD
      slack := (p.slack t:ℝ)/10000
      last := p.last t
      slack_nn := by positivity
      slack_lt := by
        rw [div_lt_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (roomD_pos ok))]
        exact_mod_cast (layer ok t ht.1 ht.2).1 }
  else
    { room := 1, slack := 0, last := p.last t, slack_nn := le_rfl, slack_lt := zero_lt_one }

theorem rule_spec (ok : p.planOK=true) {t : ℕ} (hl : p.start ≤ t) (ht : t < p.stop) :
    (rule ok t).room = (p.roomN t:ℝ)/p.roomD ∧
      (rule ok t).slack = (p.slack t:ℝ)/10000 ∧ (rule ok t).last = p.last t := by
  simp only [rule,dif_pos (And.intro hl ht),and_self]

def plan (ok : p.planOK=true) : Plan p.n where
  start := p.start
  stop := p.stop
  rule := rule ok
  beta := p.beta
  lost := p.lost
  repair := p.repair
  ord := (header ok).2.1
  space := (header ok).2.2.1
  counts := fun t hl ht => ⟨(layer ok t hl ht).2.1,(layer ok t hl ht).2.2.1⟩
  plain := fun t hl ht => (layer ok t hl ht).2.2.2.1
  terminal := (header ok).2.2.2.2
  modes := by
    intro t hl ht
    obtain ⟨hr,hs,hlast⟩ := rule_spec ok hl ht
    rw [hr,hs,hlast]
    rcases (layer ok t hl ht).2.2.2.2.2 with ⟨hz,h⟩ | h
    · refine Or.inl ⟨by simp [hz],?_⟩
      rw [le_div_iff₀ (Nat.cast_pos.mpr (roomD_pos ok))]
      exact_mod_cast h
    · right
      rw [div_lt_iff₀ (by norm_num)]
      exact_mod_cast h

theorem plan_room (ok : p.planOK=true) {t : ℕ} (hl : p.start ≤ t) (ht : t < p.stop) :
    ((plan ok).rule t).room = ((p.n-t:ℕ):ℝ) -
      (p.ell:ℝ)*((p.n-p.stop:ℕ):ℝ)/(((p.n-p.stop:ℕ):ℝ)+p.ell) :=
  (rule_spec ok hl ht).1.trans (room_exact ok ht.le)

theorem marked_iff (ok : p.planOK=true) {t l : ℕ} (hl : p.start ≤ t) (_ht : t ≤ p.stop) :
    l ∈ lengths (plan ok) t ↔ p.marked t l = true := by
  change l ∈ ((if p.repair t then {0} else ∅) ∪
    if t < p.stop then Icc (⌊(rule ok t).slack⌋₊+1) (rule ok t).last else ∅) ↔ _
  rw [mem_union,marked]
  by_cases he : l=0
  · subst l
    cases hb : p.repair t <;> by_cases hc : t < p.stop <;> simp [hc]
  · rw [if_neg he]
    have hn : l ∉ (if p.repair t then ({0} : Finset ℕ) else ∅) := by
      split <;> simp [he]
    rw [or_iff_right hn,decide_eq_true_eq]
    by_cases hc : t < p.stop
    · obtain ⟨_,hs,hlast⟩ := rule_spec ok hl hc
      rw [if_pos hc,mem_Icc,← Nat.lt_iff_add_one_le,Nat.floor_lt (rule ok t).slack_nn,hs,hlast,
        div_lt_iff₀ (by norm_num),and_iff_right hc]
      norm_cast
    · simp [hc]

theorem length_bound (ok : p.planOK=true) {t l : ℕ} (hl : p.start ≤ t) (ht : t ≤ p.stop)
    (h : l ∈ lengths (plan ok) t) : l ≤ p.last t := by
  have hh := (marked_iff ok hl ht).mp h
  rw [marked] at hh
  split at hh
  · next e => rw [e];exact Nat.zero_le _
  · exact (of_decide_eq_true hh).2.2

theorem each_spec (ok : p.planOK=true) {test : ℕ → ℕ → Bool}
    (h : p.each test = true) {t l : ℕ} (hl : p.start ≤ t) (ht : t ≤ p.stop)
    (hmem : l ∈ lengths (plan ok) t) : test t l = true := by
  have h1 := HallFixed.all_spec _ _ h t (Nat.lt_succ_of_le ht)
  rw [if_neg (not_lt.mpr hl)] at h1
  have h2 := HallFixed.all_spec _ _ h1 l (Nat.lt_succ_of_le (length_bound ok hl ht hmem))
  rwa [if_pos ((marked_iff ok hl ht).mp hmem)] at h2

theorem population_eq (p : Program) (t l : ℕ) :
    p.population t l = Route.population p.n t l := by
  simp only [population,Route.population,HallFixed.bin_eq]

end
end Program
end TreeAudit.PlanFixed

import TreeAudit.LocalFixed

/-! A natural-number program and its boolean predicate give a genuine
    Route.Plan, Route.Fees, and the aggregate real budget for every rate
    dominated by the provided mass and moment upper bounds. -/
open Finset hiding val
open TreeAudit.Route TreeAudit.PsiFixed TreeAudit.BudgetFixed TreeAudit.FeeFixed
namespace TreeAudit.PlanFixed.Program

variable (p : Program)
def feeOK (i l : ℕ) : Bool :=
  decide (0 < p.moment i l ∧ 0 < p.population i l ∧
    charge p.Q (p.mass i l) (p.rate i l) (p.population i l) < p.gain i l) &&
  if l = 0 then
    HallFixed.check p.Q (p.moment i 0) (p.gain i 0) p.n i (p.lost i) (decide (i=p.stop))
  else p.localOK i l

def piece (i l : ℕ) := budget p.Q
  (gap p.Q (p.gain i l) (p.mass i l) (p.rate i l) (p.population i l))

def costAt (i : ℕ) : ℕ :=
  LogFixed.total (fun l => if p.marked i l then p.piece i l else 0) (p.last i + 1)

def cost : ℕ :=
  LogFixed.total (fun i => if p.start ≤ i then p.costAt i else 0) (p.stop+1)

def checked : Bool := p.planOK && p.each p.feeOK && decide (p.cost < p.Q)

noncomputable section
variable {p}

theorem validPlan (h : p.checked = true) : p.planOK = true :=
  ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1

theorem fees_ok (h : p.checked = true) {i l : ℕ} (hlo : p.start ≤ i) (hhi : i ≤ p.stop)
    (hlen : l ∈ lengths (plan (validPlan h)) i) : p.feeOK i l = true :=
  each_spec (validPlan h) ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2
    hlo hhi hlen

theorem item (h : p.checked = true) {i l : ℕ} (hlo : p.start ≤ i) (hhi : i ≤ p.stop)
    (hlen : l ∈ lengths (plan (validPlan h)) i) :
    0 < p.moment i l ∧ valid p.Q (p.gain i l) (p.mass i l) (p.rate i l)
      (Route.population p.n i l) := by
  have he := fees_ok h hlo hhi hlen
  rw [feeOK,Bool.and_eq_true,decide_eq_true_eq,population_eq] at he
  exact he.1

def fees (h : p.checked = true) : Fees (plan (validPlan h)) := by
  have hQ := (header (validPlan h)).1
  apply makeFees hQ (fun i l => val p.Q (p.moment i l)) p.gain
  · exact fun i hlo hhi l he => div_pos (Nat.cast_pos.mpr (item h hlo hhi he).1)
      (Nat.cast_pos.mpr hQ)
  · intro i hlo hhi l he hl
    have h1 := fees_ok h hlo hhi.le he
    rw [feeOK,Bool.and_eq_true,if_neg hl.ne'] at h1
    obtain ⟨hd,hcap,hb,hsub,hg⟩ := local_parameters (validPlan h) hlo hhi h1.2
    exact ⟨_,_,_,_,hd,le_rfl,hcap,hb,hsub,hg⟩
  · intro i hlo hhi rep x hx
    have hz : 0 ∈ lengths (plan (validPlan h)) i := by
      unfold lengths
      apply mem_union_left
      rw [if_pos rep]
      exact mem_singleton_self _
    have hall := fees_ok h hlo hhi hz
    rw [feeOK,Bool.and_eq_true,if_pos rfl] at hall
    obtain ⟨hb,hab,ht,hl,hs,hg⟩ := HallFixed.parameters hall.2 hx
    exact ⟨_,_,_,_,_,hb,hab,ht,le_rfl,hl,hs,hg⟩

theorem moment_eq (h : p.checked = true) (i l : ℕ) :
    (fees h).moment i l = val p.Q (p.moment i l) := rfl

theorem divisor_eq (h : p.checked = true) (i l : ℕ) :
    (fees h).divisor i l = Real.exp (val p.Q (p.gain i l)) := rfl

theorem costAt_eq (ok : p.planOK = true) {i : ℕ} (hl : p.start ≤ i) (ht : i ≤ p.stop) :
    p.costAt i = ∑ l ∈ lengths (plan ok) i, p.piece i l := by
  have hs : (range (p.last i + 1)).filter (fun l => p.marked i l = true) =
      lengths (plan ok) i := by
    ext l
    rw [mem_filter,mem_range,Nat.lt_succ_iff,← marked_iff ok hl ht]
    exact ⟨And.right,fun e => ⟨length_bound ok hl ht e,e⟩⟩
  rw [costAt,LogFixed.total_eq,← sum_filter,hs]

theorem cost_eq (ok : p.planOK = true) :
    p.cost = ∑ i ∈ Icc p.start p.stop, ∑ l ∈ lengths (plan ok) i, p.piece i l := by
  have hs : (range (p.stop+1)).filter (fun i => p.start ≤ i) = Icc p.start p.stop := by
    ext l
    rw [mem_filter,mem_range,Nat.lt_succ_iff,mem_Icc,and_comm]
  rw [cost,LogFixed.total_eq,← sum_filter,hs]
  exact sum_congr rfl fun i hi => costAt_eq ok (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

theorem cost_lt (h : p.checked = true) : p.cost < p.Q :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2

theorem sumBudget (h : p.checked = true) (R : ℕ → ℕ → ℝ)
    (hr : ∀ i ∈ Icc p.start p.stop, ∀ l ∈ lengths (plan (validPlan h)) i,
        R i l ≤ val p.Q (p.mass i l) * val p.Q (p.rate i l)) :
    (fees h).sumBudget R < 1 := by
  apply FeeFixed.sumBudget (header (validPlan h)).1 (fees h) R p.gain p.mass p.rate _ hr
  · intro i hi l hl
    exact (item h (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 hl).2
  · have hb := cost_lt h
    rw [cost_eq (validPlan h)] at hb
    simp only [piece,population_eq] at hb
    exact hb
  · intro i _ l _
    rw [divisor_eq,Real.log_exp]

theorem start_empty (h : p.checked = true) (h0 : p.last p.start = 0)
    (hp : p.repair p.start = false) :
    lengths (plan (validPlan h)) p.start = ∅ := by
  apply eq_empty_iff_forall_not_mem.mpr
  intro l hl
  have e := (marked_iff (validPlan h) le_rfl (header (validPlan h)).2.1).mp hl
  rw [marked] at e
  split at e
  · simp [hp] at e
  · next hn =>
    rw [decide_eq_true_eq,h0] at e
    omega

end
end TreeAudit.PlanFixed.Program

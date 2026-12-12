import TreeAudit.PlanFixed

/-! A6 and A9. Express the local threshold, cap and logarithmic
    price lower bound using naturals only. -/
open Finset hiding val
open TreeAudit.Route TreeAudit.PsiFixed TreeAudit.BudgetFixed TreeAudit.FeeFixed
namespace TreeAudit.PlanFixed.Program

variable (p : Program)

def place (i l : ℕ) := if l=1 ∧ p.beta i ≠ 1 then i+1 else 1

def cutoffRank (i l : ℕ) :=
  if l = p.last i then max (p.last i) (up (p.roomN i) p.roomD) else l

/-- W/V is the ratio of the threshold to the cap. -/
def W (i l : ℕ) :=
  (p.roomN i * 10000 - p.slack i * p.roomD) * p.cutoffRank i l
def V (i l : ℕ) :=
  2 * p.roomD * (p.cutoffRank i l * 10000 - p.slack i)

def bN (i l : ℕ) :=
  if l=1 then p.W i l / p.V i l + 1
  else l * (p.W i l - p.V i l) * (p.n-i) * p.roomD
def bD (i l : ℕ) := if l=1 then 1 else p.V i l * p.roomN i
def cap (i l : ℕ) := if 2 ≤ l then up (p.Q*(p.n-i)*p.roomD) (p.roomN i) else p.Q
def rawFee (i l : ℕ) :=
  localRaw p.Q (p.moment i l) (p.cap i l) (p.bN i l) (p.bD i l) (p.beta i)
def localFee (i l : ℕ) := p.rawFee i l - logCost p.Q (p.place i l)

def localOK (i l : ℕ) : Bool := decide (
  p.slack i < p.cutoffRank i l * 10000 ∧ (l = 1 ∨ p.V i l ≤ p.W i l) ∧
  logCost p.Q (p.place i l) ≤ p.rawFee i l ∧ p.gain i l ≤ p.localFee i l)

noncomputable section
variable {p} {i l a b : ℕ}

theorem ceil_ratio (hb : 0<b) (a : ℕ) : ⌈(a:ℝ)/b⌉₊ = up a b := by
  refine le_antisymm (Nat.ceil_le.mpr (up_real _ hb)) ?_
  have H : a ≤ ⌈(a:ℝ)/b⌉₊ * b := by
    have h := (div_le_iff₀ (Nat.cast_pos.mpr hb)).mp (Nat.le_ceil ((a:ℝ)/b))
    exact_mod_cast h
  apply Nat.le_of_lt_succ
  unfold up
  rw [Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
  omega

theorem floor_ratio (hb : 0<b) (a : ℕ) : ⌊(a:ℝ)/b⌋₊ = a/b := by
  refine le_antisymm ?_ (Nat.le_floor (down_real _ hb))
  rw [Nat.le_div_iff_mul_le hb]
  have h := (le_div_iff₀ (Nat.cast_pos.mpr hb)).mp
    (Nat.floor_le (by positivity : 0 ≤ (a:ℝ)/b))
  exact_mod_cast h

theorem cap_upper (ok : p.planOK=true) (hlo : p.start ≤ i) (hhi : i < p.stop) (l : ℕ) :
    limitWeight (rule ok i) (p.n-i) l ≤ val p.Q (p.cap i l) := by
  have hQ := (header ok).1
  have hp : 0 < (p.Q:ℝ) := by positivity
  rw [limitWeight,cap]
  split
  · rw [Rule.ceiling,(rule_spec ok hlo hhi).1]
    apply le_trans _ (val_up hQ (p.Q*(p.n-i)*p.roomD) (roomN_pos ok hlo hhi))
    apply le_of_eq
    rw [Nat.cast_mul,Nat.cast_mul,div_div_eq_mul_div]
    ring_nf
    rw [mul_assoc _ (p.Q:ℝ),mul_inv_cancel₀ hp.ne',mul_one]
  · rw [val,div_self hp.ne']

theorem V_pos (ok : p.planOK=true) (h : p.slack i < p.cutoffRank i l * 10000) :
    0 < p.V i l :=
  Nat.mul_pos (Nat.mul_pos (by decide) (roomD_pos ok)) (Nat.sub_pos_of_lt h)

/-- Exact identity for T_l/C_t before the l=1 floor operation. -/
theorem normalized (ok : p.planOK=true) (hlo : p.start ≤ i) (hhi : i < p.stop)
    (h : p.slack i < p.cutoffRank i l * 10000) :
    (rule ok i).demand (p.n-i) l / (rule ok i).ceiling (p.n-i) =
      (p.W i l:ℝ)/p.V i l := by
  obtain ⟨hr,hs,hl⟩ := rule_spec ok hlo hhi
  have hcmp : Clipping.rank l (rule ok i).last ⌈(rule ok i).room⌉₊ = p.cutoffRank i l := by
    rw [hl,hr,ceil_ratio (roomD_pos ok)]
    rfl
  have hg : 0 < ((p.n-i:ℕ):ℝ) := Nat.cast_pos.mpr (by have := (header ok).2.2.1;omega)
  have hN : 0 < (p.roomN i:ℝ) := Nat.cast_pos.mpr (roomN_pos ok hlo hhi)
  have hD : 0 < (p.roomD:ℝ) := Nat.cast_pos.mpr (roomD_pos ok)
  have hsl : 0 < ((p.cutoffRank i l:ℝ)*10000 - p.slack i) :=
    sub_pos.mpr (by exact_mod_cast h)
  have h1 := (layer ok i hlo hhi).1
  rw [Rule.demand,Clipping.threshold,hcmp,Rule.limit,Rule.amp,Rule.ceiling,hr,hs,
      W,V,Nat.cast_mul,Nat.cast_sub h1.le,Nat.cast_mul (2*p.roomD) _,Nat.cast_sub h.le]
  push_cast only [Nat.cast_mul,Nat.cast_ofNat]
  generalize ((p.n-i:ℕ):ℝ) = g at *
  generalize (p.roomN i:ℝ) = R at *
  generalize (p.roomD:ℝ) = D at *
  generalize (p.slack i:ℝ) = u at *
  generalize (p.cutoffRank i l:ℝ) = a at *
  field_simp
  ring

theorem quota_exact (ok : p.planOK=true) (hlo : p.start ≤ i) (hhi : i < p.stop)
    (h : p.slack i < p.cutoffRank i l * 10000)
    (hb : l = 1 ∨ p.V i l ≤ p.W i l) :
    (p.bN i l:ℝ) / p.bD i l = quota (rule ok i) (p.n-i) l := by
  have hv := V_pos ok h
  have ht := normalized ok hlo hhi h
  rw [bN,bD,quota]
  by_cases h1 : l=1
  · subst l
    rw [if_pos rfl, if_pos rfl, if_pos rfl, ht, floor_ratio hv]
    norm_num
  · rw [if_neg h1, if_neg h1, if_neg h1]
    have hg : 0 < p.n-i := by have := (header ok).2.2.1;omega
    have hcap := (rule ok i).ceiling_pos hg
    have hdem := (div_eq_iff hcap.ne').mp ht
    rw [hdem,Rule.ceiling,(rule_spec ok hlo hhi).1]
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (hb.resolve_left h1),Nat.cast_mul]
    have hn : 0 < (p.roomN i:ℝ) := Nat.cast_pos.mpr (roomN_pos ok hlo hhi)
    have hd : 0 < (p.roomD:ℝ) := Nat.cast_pos.mpr (roomD_pos ok)
    have hv' : 0 < (p.V i l:ℝ) := Nat.cast_pos.mpr hv
    field_simp
    ring

theorem local_parameters (ok : p.planOK=true) (hlo : p.start ≤ i) (hhi : i < p.stop)
    (h : p.localOK i l = true) :
    0 < p.bD i l ∧ limitWeight (rule ok i) (p.n-i) l ≤ val p.Q (p.cap i l) ∧
    (p.bN i l:ℝ) / p.bD i l ≤ quota (rule ok i) (p.n-i) l ∧
    logCost p.Q (places i (p.beta i) l) ≤ p.rawFee i l ∧
    p.gain i l ≤ localGain p.Q (p.moment i l) (p.cap i l) (p.bN i l)
      (p.bD i l) (p.beta i) (places i (p.beta i) l) := by
  rw [localOK,decide_eq_true_eq] at h
  refine ⟨?_,cap_upper ok hlo hhi l,(quota_exact ok hlo hhi h.1 h.2.1).le,h.2.2⟩
  rw [bD]
  split
  · decide
  · exact Nat.mul_pos (V_pos ok h.1) (roomN_pos ok hlo hhi)

end
end TreeAudit.PlanFixed.Program

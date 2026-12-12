import TreeAudit.LogFixed
import TreeAudit.Budget

open Finset hiding val
open TreeAudit.PsiFixed TreeAudit.BudgetFixed TreeAudit.LogFixed
namespace TreeAudit.FeeFixed
/-! The integral local and Hall fees in criterion A and the joint
    integer comparison. The positive logarithmic margins must be checked
    explicitly before any natural subtraction. -/

def powerLog (Q a b s t : ℕ) := lo Q a b * s / t

/-- Local factor without the allowance multiplier. Inputs u and c are
    scaled by Q, the threshold is the exact fraction s/t. -/
def localPart (Q u c s t : ℕ) :=
  powerLog Q (Q*Q+u*c) (Q*Q) (s*Q) (t*c)

def logCost (Q a : ℕ) := if a=1 then 0 else hi Q a

def localRaw (Q u c s t beta : ℕ) := localPart Q u c s t + lo Q beta 1

def localGain (Q u c s t beta a : ℕ) := localRaw Q u c s t beta - logCost Q a

/-- The shadow size lower bound after the allowance is a/b.
    The shadow penalty exponent lower bound is s/t. -/
def hallGain (Q u a b s t : ℕ) := lo Q a b + powerLog Q (Q+u) Q s t

def scaledMul (Q x y : ℕ) := up (x*y) Q

def charge (Q mass rate count : ℕ) := hi Q count + scaledMul Q mass rate

def valid (Q gain mass rate count : ℕ) :=
  0 < count ∧ charge Q mass rate count < gain

def gap (Q gain mass rate count : ℕ) := gain - charge Q mass rate count

noncomputable section
variable {Q a b s t u c beta mass rate gain count : ℕ}

theorem val_add (Q a b : ℕ) : val Q (a+b) = val Q a + val Q b := by
  unfold val; rw [Nat.cast_add,add_div]

theorem val_sub (Q : ℕ) (h : b ≤ a) : val Q (a-b) = val Q a - val Q b := by
  unfold val; rw [Nat.cast_sub h,sub_div]

theorem scaledMul_bound (hQ : 0<Q) (x y : ℕ) :
    val Q x * val Q y ≤ val Q (scaledMul Q x y) := by
  apply le_trans _ (val_up hQ (x*y) hQ)
  unfold val
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

theorem power_log_le (hQ : 0<Q) (hb : 0<b) (hab : b≤a) (ht : 0<t) :
    val Q (powerLog Q a b s t) ≤ ((s:ℝ)/t)*Real.log ((a:ℝ)/b) := by
  calc
    _ ≤ ((s:ℝ)/t)*val Q (lo Q a b) := by
      apply le_trans (div_le_div_of_nonneg_right
        (down_real (lo Q a b*s) ht) (Nat.cast_nonneg Q))
      rw [Nat.cast_mul]
      unfold val
      exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (lo_scaled hQ hb hab) (by positivity)

/-- Increasing a positive cap c weakens log(1+U*c)/c. This handles the
    cap rounded upwards before evaluating a group of columns. -/
theorem cap_antitone {U C E : ℝ} (hu : 0 ≤ U) (hc : 0<C) (hce : C ≤ E) :
    Real.log (1+U*E)/E ≤ Real.log (1+U*C)/C := by
  have he := hc.trans_le hce
  have a : 0 < 1+U*C := by positivity
  have b : 0 < 1+U*E := by positivity
  have lo := Real.log_le_sub_one_of_pos (inv_pos.mpr a)
  rw [Real.log_inv] at lo
  have lo' : U*C / (1+U*C) ≤ Real.log (1+U*C) := by
    rw [show U*C/(1+U*C) = 1-(1+U*C)⁻¹ by field_simp]
    linarith only [lo]
  have hi := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne'] at hi
  have hi' := mul_le_mul_of_nonneg_right hi hc.le
  have lo'' := mul_le_mul_of_nonneg_right lo' (sub_nonneg.mpr hce)
  have heq : ((1+U*E)/(1+U*C)-1)*C = (U*C/(1+U*C))*(E-C) := by field_simp; ring
  rw [heq] at hi'
  rw [div_le_div_iff₀ he hc]
  linarith only [hi',lo'']

theorem localPart_bound (hQ : 0<Q) (ht : 0<t)
    {U C B : ℝ} (hu : val Q u ≤ U) (hc : 0 < C) (hcap : C ≤ val Q c)
    (hb : (s:ℝ)/t ≤ B) :
    val Q (localPart Q u c s t) ≤ B/C * Real.log (1+U*C) := by
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hu0 := (val_nn _ _).trans hu
  have hc0 := hc.trans_le hcap
  have hcn : 0 < c := by
    by_contra! h
    have hcz : c=0 := Nat.eq_zero_of_le_zero h
    simp [hcz,val] at hc0
  have hb0 : 0 ≤ B := le_trans (by positivity : (0:ℝ) ≤ s/t) hb
  have hbase : ((Q*Q+u*c:ℕ):ℝ)/((Q*Q:ℕ):ℝ) = 1 + val Q u * val Q c := by
    unfold val
    push_cast
    field_simp
  have he : ((s*Q:ℕ):ℝ)/((t*c:ℕ):ℝ) = ((s:ℝ)/t) / val Q c := by
    unfold val;push_cast;rw [div_div_eq_mul_div];ring
  unfold localPart
  apply (power_log_le hQ (by positivity : 0<Q*Q)
    (Nat.le_add_right _ (u*c)) (by positivity : 0<t*c)).trans
  rw [hbase,he]
  have hlog : 0 ≤ Real.log (1+val Q u * val Q c) :=
    Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (val_nn _ _) hc0.le))
  have hlog' : Real.log (1+val Q u*val Q c) ≤ Real.log (1+U*val Q c) :=
    Real.log_le_log (by have := val_nn Q u; positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_right hu hc0.le) _)
  calc
    _ ≤ B / val Q c * Real.log (1+U*val Q c) :=
      mul_le_mul (div_le_div_of_nonneg_right hb hc0.le) hlog' hlog (div_nonneg hb0 hc0.le)
    _ = B * (Real.log (1+U*val Q c)/val Q c) := by ring
    _ ≤ B * (Real.log (1+U*C)/C) := mul_le_mul_of_nonneg_left (cap_antitone hu0 hc hcap) hb0
    _ = _ := by ring

theorem logCost_upper (hQ : 0<Q) (ha : 0<a) :
    Real.log (a:ℝ) ≤ val Q (logCost Q a) := by
  unfold logCost
  by_cases e : a=1
  · simp [e,val]
  rw [if_neg e]
  exact hi_scaled hQ ha

theorem local_bound (hQ : 0<Q) (ht : 0<t) (ha : 0<a) (hbeta : 0<beta)
    {U C B : ℝ} (hu : val Q u ≤ U) (hc : 0 < C) (hcap : C ≤ val Q c)
    (hb : (s:ℝ)/t ≤ B) (hsub : logCost Q a ≤ localRaw Q u c s t beta) :
    val Q (localGain Q u c s t beta a) ≤
      Real.log ((beta:ℝ)/a*(1+U*C)^(B/C)) := by
  have hu0 := (val_nn _ _).trans hu
  have hl := localPart_bound hQ ht hu hc hcap hb
  have hn : val Q (lo Q beta 1) ≤ Real.log (beta:ℝ) := by
    simpa using lo_scaled hQ (by decide : 0 < 1) hbeta
  have hlog := logCost_upper hQ ha
  rw [localGain,val_sub _ hsub,localRaw,val_add, Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_rpow (by positivity)]
  linarith only [hl,hn,hlog]

theorem shadow_bound (hQ : 0<Q) (hb : 0<b) (hab : b ≤ a) (ht : 0<t)
    {U L B : ℝ} (hu : val Q u ≤ U) (hl : (a:ℝ)/b ≤ L) (hs : (s:ℝ)/t ≤ B) :
    val Q (hallGain Q u a b s t) ≤ Real.log (L*(1+U)^B) := by
  have hu0 := (val_nn _ _).trans hu
  have hp : 0 < (a:ℝ)/b := by have := hb.trans_le hab; positivity
  have hp' := hp.trans_le hl
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have he : ((Q+u:ℕ):ℝ)/Q = 1 + val Q u := by
    rw [Nat.cast_add,add_div,div_self hq.ne']
    rfl
  rw [hallGain,val_add,Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity)]
  refine add_le_add ((lo_scaled hQ hb hab).trans (Real.log_le_log hp hl)) ?_
  apply (power_log_le hQ hQ (Nat.le_add_right Q u) ht).trans
  rw [he]
  have h0 : 0 ≤ (s:ℝ)/t := by positivity
  have hv := val_nn Q u
  exact mul_le_mul hs (Real.log_le_log (by positivity) (add_le_add_left hu _))
    (Real.log_nonneg (le_add_of_nonneg_right hv)) (h0.trans hs)

theorem row_bound (hQ : 0<Q)
    {R D : ℝ} (hd : 0<D) (hv : valid Q gain mass rate count)
    (hg : val Q gain ≤ Real.log D)
    (hr : R ≤ val Q mass * val Q rate) :
    (count:ℝ)*(Real.exp R/D) ≤ val Q (budget Q (gap Q gain mass rate count)) := by
  rw [← mul_div_assoc]
  refine budget_log hQ hd (Nat.cast_pos.mpr hv.1) ?_
  rw [gap,val_sub _ hv.2.le,charge,val_add]
  linarith only [hg,hi_scaled hQ hv.1,hr.trans (scaledMul_bound hQ mass rate)]

open TreeAudit.Route TreeAudit.Candidate
variable {n i l : ℕ} {p : Plan n}

/-- Sufficient integer input for a local witness price. -/
theorem route_price (hQ : 0<Q) (ht : 0<t) (hbeta : 0<beta)
    {rule : Rule} {g : ℕ} (hg : 0<g)
    {U : ℝ} (hu : val Q u ≤ U) (hc : limitWeight rule g l ≤ val Q c)
    (hb : (s:ℝ)/t ≤ quota rule g l)
    (hsub : logCost Q (places i beta l) ≤ localRaw Q u c s t beta)
    (hgain : gain ≤ localGain Q u c s t beta (places i beta l)) :
    Real.exp (val Q gain) ≤ price rule g i beta l U := by
  have hcap : 0 < limitWeight rule g l := by
    unfold limitWeight
    split
    · exact rule.ceiling_pos hg
    · exact zero_lt_one
  have hpos : 0 < places i beta l := by unfold places;split <;> omega
  have hu0 := (val_nn _ _).trans hu
  have hp : 0 < price rule g i beta l U := by
    unfold price
    positivity
  rw [← Real.log_le_log_iff (by positivity) hp,Real.log_exp]
  apply le_trans _ (local_bound hQ ht hpos hbeta hu hcap hc hb hsub)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hgain) (Nat.cast_nonneg _)

/-- Sufficient integer input at one eligible Hall witness size. -/
theorem candidate_value (hQ : 0<Q) (hb : 0<b) (hab : b ≤ a) (ht : 0<t)
    {g e x : ℕ} {leaf : Bool} {U : ℝ} (hu : val Q u ≤ U)
    (hl : (a:ℝ)/b ≤ cutoff leaf x g - e)
    (hs : (s:ℝ)/t ≤ (g:ℝ)^2 * ratio leaf x g/2 *
      (1 - (e:ℝ)/cutoff leaf x g) - g)
    (hgain : gain ≤ hallGain Q u a b s t) :
    (e:ℝ)+1 ≤ cutoff leaf x g ∧ Real.exp (val Q gain) ≤ value g e U leaf x := by
  have h1 : (1:ℝ) ≤ (a:ℝ)/b := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hb),one_mul]
    exact_mod_cast hab
  have hpos : 0 < cutoff leaf x g - e := by linarith only [hl,h1]
  have hu0 := (val_nn _ _).trans hu
  have hp : 0 < value g e U leaf x := by unfold value;positivity
  refine ⟨by linarith only [hl,h1],?_⟩
  rw [← Real.log_le_log_iff (by positivity) hp,Real.log_exp]
  apply le_trans _ (shadow_bound hQ hb hab ht hu hl hs)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hgain) (Nat.cast_nonneg _)


/-- Create actual Fees directly from per-eligible integer lower gains,
    including the minimum over Hall witnesses. -/
def makeFees (hQ : 0<Q) (U : ℕ → ℕ → ℝ) (gain : ℕ → ℕ → ℕ)
    (hu : ∀ i, p.start ≤ i → i ≤ p.stop → ∀ l ∈ lengths p i, 0 < U i l)
    (localProof : ∀ i, p.start ≤ i → i < p.stop → ∀ l ∈ lengths p i, 0 < l →
      ∃ v c s t : ℕ, 0<t ∧ val Q v ≤ U i l ∧
        limitWeight (p.rule i) (n-i) l ≤ val Q c ∧
        (s:ℝ)/t ≤ quota (p.rule i) (n-i) l ∧
        logCost Q (places i (p.beta i) l) ≤ localRaw Q v c s t (p.beta i) ∧
        gain i l ≤ localGain Q v c s t (p.beta i) (places i (p.beta i) l))
    (hallProof : ∀ i, p.start ≤ i → i ≤ p.stop → p.repair i=true →
      ∀ x, Eligible n i (decide (i=p.stop)) x →
        ∃ v a b s t : ℕ, 0<b ∧ b≤a ∧ 0<t ∧ val Q v ≤ U i 0 ∧
        (a:ℝ)/b ≤ cutoff (decide (i=p.stop)) x (n-i) - p.lost i ∧
        (s:ℝ)/t ≤ ((n-i:ℕ):ℝ)^2 * ratio (decide (i=p.stop)) x (n-i)/2 *
          (1 - (p.lost i:ℝ)/cutoff (decide (i=p.stop)) x (n-i)) - (n-i:ℕ) ∧
        gain i 0 ≤ hallGain Q v a b s t) : Fees p where
  moment := U
  divisor := fun i l => Real.exp (val Q (gain i l))
  amount := hu
  positive := fun _ _ _ _ _ => Real.exp_pos _
  witness := by
    intro i hlo hhi l hlen hl
    obtain ⟨v,c,s,t,ht,hv,hc,hb,hsub,hlg⟩ := localProof i hlo hhi l hlen hl
    exact route_price hQ ht (p.counts _ hlo hhi).1 (by have := p.space;omega) hv hc hb hsub hlg
  shadow := by
    intro i hlo hhi rep x hx
    obtain ⟨v,a,b,s,t,hb,hab,ht,hv,hl,hs,hg⟩ := hallProof i hlo hhi rep x hx
    exact candidate_value hQ hb hab ht hv hl hs hg

/-- Integer Taylor budgets suffice for the literal nested Route.Fees.sumBudget.
    R may be any initial analytic upper bound that is dominated by the rounded
    mass and rate data. The log hypotheses are identities for makeFees. -/
theorem sumBudget (hQ : 0<Q) (f : Fees p) (R : ℕ → ℕ → ℝ)
    (gain mass rate : ℕ → ℕ → ℕ)
    (hg : ∀ i ∈ Icc p.start p.stop, ∀ l ∈ lengths p i,
      val Q (gain i l) ≤ Real.log (f.divisor i l))
    (hr : ∀ i ∈ Icc p.start p.stop, ∀ l ∈ lengths p i,
      R i l ≤ val Q (mass i l) * val Q (rate i l))
    (hv : ∀ i ∈ Icc p.start p.stop, ∀ l ∈ lengths p i,
      valid Q (gain i l) (mass i l) (rate i l) (population n i l))
    (budgetLt : (∑ i ∈ Icc p.start p.stop, ∑ l ∈ lengths p i,
      budget Q (gap Q (gain i l) (mass i l) (rate i l) (population n i l))) < Q) :
    f.sumBudget R < 1 := by
  have point (i) (hi : i ∈ Icc p.start p.stop) (l) (hl : l ∈ lengths p i) :=
    row_bound hQ (f.positive i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 l hl)
      (hv i hi l hl) (hg i hi l hl) (hr i hi l hl)
  unfold Fees.sumBudget
  apply lt_of_le_of_lt (sum_le_sum (fun i hi => sum_le_sum (point i hi)))
  simp only [val,div_eq_mul_inv,← sum_mul,← Nat.cast_sum]
  rw [← div_eq_mul_inv,div_lt_one (Nat.cast_pos.mpr hQ)]
  exact_mod_cast budgetLt

end
end TreeAudit.FeeFixed

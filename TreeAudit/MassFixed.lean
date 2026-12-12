import TreeAudit.PrefixProgram

/-! Natural arithmetic for the affine multipliers and initial charge.
    Each cap is rounded once after the exact product has been formed. -/
open Finset hiding val
open TreeAudit.PsiFixed TreeAudit.HallFixed
namespace TreeAudit.PlanFixed.Program

variable (p : Program)

def ampN (i : ℕ) := 2 * p.roomN i * 10000
def ampD (i : ℕ) := p.roomN i*10000 - p.slack i*p.roomD

def scaleN (i t : ℕ) :=
  SpectralFixed.product (fun k => p.ampN (i+k)) (t-i)
def scaleD (i t : ℕ) :=
  SpectralFixed.product (fun k => p.ampD (i+k)) (t-i) * bin (p.n-i) (t-i)

def directN (i t : ℕ) :=
  SpectralFixed.product (fun k => (p.n-(i+k))*p.roomD) (t-i)
def directD (i t : ℕ) :=
  SpectralFixed.product (fun k => p.roomN (i+k)) (t-i)

def mult (i t : ℕ) := up (p.Q * ((t-i+1)*p.scaleN i t)) (p.scaleD i t)

def direct (i t : ℕ) := up (p.Q * p.directN i t) (p.directD i t)

def blend (D : ℕ → ℕ) (i r : ℕ) :=
  let w := (p.stop-i)*r
  min p.Q (up (p.Q * (D i * (w+min p.start r * (p.n-p.stop))))
    (D (i+1)*w))

def checkMass (R₀ t l : ℕ) : Bool :=
  let keys := if l=0 then (p.n-t)*t else if l=1 then t+1 else l
  let reuse := if 2 ≤ l then t-p.start+1 else 1
  decide (keys * reuse * p.scaleN p.start t * R₀ ≤ p.mass t l * p.scaleD p.start t)

noncomputable section
variable {p} {i t r : ℕ} {D : ℕ → ℕ}

theorem ratio_bound {Q b : ℕ} (hQ : 0 < Q) (a : ℕ) (hb : 0<b) :
    (a:ℝ)/b ≤ val Q (up (Q*a) b) := by
  apply le_trans _ (val_up hQ _ hb)
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  rw [Nat.cast_mul, mul_div_assoc,mul_div_cancel_left₀ _ hp.ne']

theorem ampD_pos (hp : p.checked=true) (hl : p.start ≤ i) (hi : i<p.stop) :
    0 < p.ampD i := Nat.sub_pos_of_lt (layer (validPlan hp) i hl hi).1

theorem amp_eq (hp : p.checked=true) (hl : p.start ≤ i) (hi : i<p.stop) :
    2 * ((plan (validPlan hp)).rule i).amp = (p.ampN i:ℝ)/p.ampD i := by
  have ok := validPlan hp
  have h := (layer ok i hl hi).1
  have hd : 0 < (p.roomD:ℝ) := Nat.cast_pos.mpr (roomD_pos ok)
  have ht : (p.slack i:ℝ) * p.roomD < p.roomN i * (10000:ℝ) := by exact_mod_cast h
  have hs := sub_pos.mpr ht
  have hs' : 0 < (p.roomN i:ℝ)/p.roomD - (p.slack i:ℝ)/10000 :=
    sub_pos.mpr ((div_lt_div_iff₀ (by norm_num) hd).mpr ht)
  change 2*(rule ok i).amp = _
  rw [Route.Rule.amp,(rule_spec ok hl hi).1,(rule_spec ok hl hi).2.1,
    ampN,ampD,Nat.cast_sub h.le]
  push_cast only [Nat.cast_mul,Nat.cast_ofNat]
  rw [← mul_div_assoc,div_eq_div_iff hs'.ne' hs.ne']
  field_simp
  ring

theorem scaleD_pos (hp : p.checked=true) (hl : p.start ≤ i) (hit : i ≤ t) (ht : t ≤ p.stop) :
    0 < p.scaleD i t := by
  have := (header (validPlan hp)).2.2.1
  rw [scaleD,SpectralFixed.product_eq,bin_eq]
  refine Nat.mul_pos (prod_pos (fun k hk => ampD_pos hp (by omega) ?_)) (Nat.choose_pos (by omega))
  rw [mem_range] at hk;omega

theorem scale_eq (hp : p.checked=true) (hl : p.start ≤ i) (hit : i ≤ t) (ht : t ≤ p.stop) :
    Route.scale (plan (validPlan hp)) i (t-i) = (p.scaleN i t:ℝ)/p.scaleD i t := by
  rw [Route.scale,scaleN,scaleD,SpectralFixed.product_eq,SpectralFixed.product_eq,bin_eq,
    Nat.cast_mul,Nat.cast_prod,Nat.cast_prod,← div_div,← prod_div_distrib]
  congr 1
  apply prod_congr rfl
  intro k hk
  rw [mem_range] at hk
  exact amp_eq hp (by omega) (by omega)

theorem mult_bound (hp : p.checked=true) (hl : p.start ≤ i) (hit : i ≤ t) (ht : t ≤ p.stop) :
    ((t-i+1:ℕ):ℝ) * Route.scale (plan (validPlan hp)) i (t-i) ≤ val p.Q (p.mult i t) := by
  rw [scale_eq hp hl hit ht,← mul_div_assoc,← Nat.cast_mul]
  exact ratio_bound (header (validPlan hp)).1 _ (scaleD_pos hp hl hit ht)

theorem directD_pos (hp : p.checked=true) (hl : p.start ≤ i) (hit : i ≤ t) (ht : t ≤ p.stop) :
    0 < p.directD i t := by
  rw [directD,SpectralFixed.product_eq]
  apply prod_pos
  intro k hk
  rw [mem_range] at hk
  exact roomN_pos (validPlan hp) (by omega) (by omega)

theorem direct_eq (hp : p.checked=true) (hit : i ≤ t) (ht : t ≤ p.stop) :
    PrefixBridge.productCap p.n p.stop p.ell i (t-i) =
      (p.directN i t:ℝ)/p.directD i t := by
  rw [PrefixBridge.productCap,directN,directD,SpectralFixed.product_eq,
      SpectralFixed.product_eq,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [PrefixBridge.stepCap,← room_exact (validPlan hp) (show i+k ≤ p.stop by omega),
    div_div_eq_mul_div,Nat.cast_mul]

theorem direct_bound (hp : p.checked=true) (hl : p.start ≤ i) (hit : i ≤ t) (ht : t ≤ p.stop) :
    PrefixBridge.productCap p.n p.stop p.ell i (t-i) ≤ val p.Q (p.direct i t) := by
  rw [direct_eq hp hit ht]
  exact ratio_bound (header (validPlan hp)).1 _ (directD_pos hp hl hit ht)

theorem blend_bound (hp : p.checked=true) (hD : 0 < D (i+1)) (hi : i < p.stop) (hr : 0<r) :
    PrefixBridge.rho p.n p.stop p.start i r (fun k => val p.Q (D k)) ≤
      val p.Q (p.blend D i r) := by
  have hQ := (header (validPlan hp)).1
  have hQr : 0 < (p.Q:ℝ) := Nat.cast_pos.mpr hQ
  have hw : 0 < p.stop-i := Nat.sub_pos_of_lt hi
  have hD' : 0 < (D (i+1):ℝ) := Nat.cast_pos.mpr hD
  have hw' : 0 < ((p.stop-i:ℕ):ℝ) := Nat.cast_pos.mpr hw
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [PrefixBridge.rho,blend]
  by_cases big : p.Q ≤ up (p.Q*(D i*((p.stop-i)*r + min p.start r*(p.n-p.stop))))
      (D (i+1)*((p.stop-i)*r))
  · rw [min_eq_left big, val,div_self hQr.ne']
    exact min_le_left _ _
  rw [min_eq_right (le_of_not_ge big)]
  apply (min_le_right _ _).trans
  apply le_trans _ (ratio_bound hQ _ (Nat.mul_pos hD (Nat.mul_pos hw hr)))
  unfold PrefixBridge.scale PrefixBridge.growth val
  push_cast only [Nat.cast_mul,Nat.cast_add]
  field_simp

theorem mass_bound (hp : p.checked=true) {l R₀ : ℕ}
    (hl : p.start ≤ t) (ht : t ≤ p.stop) (hm : p.checkMass R₀ t l=true) :
    Route.initialRate (plan (validPlan hp)) (val p.Q R₀) (val p.Q (p.rate t l)) t l ≤
      val p.Q (p.mass t l) * val p.Q (p.rate t l) := by
  have hden := scaleD_pos hp (le_refl _) hl ht
  change decide (Route.keyCount p.n t l * Route.reuse p.start t l *
    p.scaleN p.start t * R₀ ≤ p.mass t l * p.scaleD p.start t) = true at hm
  have he : (Route.keyCount p.n t l:ℝ) * Route.reuse p.start t l *
      p.scaleN p.start t * R₀ ≤ (p.mass t l:ℝ) * p.scaleD p.start t := by
    exact_mod_cast of_decide_eq_true hm
  change (Route.keyCount p.n t l:ℝ) * Route.reuse p.start t l *
    Route.scale (plan (validPlan hp)) p.start (t-p.start) *
    (val p.Q R₀ * val p.Q (p.rate t l)) ≤ _
  rw [← mul_assoc,scale_eq hp (le_refl _) hl ht]
  apply mul_le_mul_of_nonneg_right _ (val_nn _ _)
  have hd' : 0 < (p.scaleD p.start t:ℝ) := Nat.cast_pos.mpr hden
  have hQ' : 0 < (p.Q:ℝ) := Nat.cast_pos.mpr (header (validPlan hp)).1
  unfold val
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hQ', ← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hd']
  exact he

theorem actual_budget (hp : p.checked=true) {R₀ : ℕ} (hm : p.each (p.checkMass R₀) = true) :
    (fees hp).sumBudget (fun t l => Route.initialRate (plan (validPlan hp))
      (val p.Q R₀) (val p.Q (p.rate t l)) t l) < 1 := by
  apply sumBudget hp
  intro i hi l hl
  have hv : p.start ≤ i ∧ i ≤ p.stop := mem_Icc.mp hi
  exact mass_bound hp hv.1 hv.2 (each_spec (validPlan hp) hm hv.1 hv.2 hl)

/-- This theorem separates the still-needed scalar Grid check from all
    prefix, fee, allowance and initial aggregate estimates. -/
theorem embed_of_grids (hp : p.checked=true) (e : ExternalInit p) (he : e.ok=true)
    (h0 : p.last p.start=0) (hplain : p.repair p.start=false)
    (hm : p.each (p.checkMass e.R0) = true)
    (grids : ∀ t ∈ Icc p.start p.stop, ∀ l ∈ Route.lengths (plan (validPlan hp)) t,
      Nonempty (Refined.Grid (e.data hp he) t l (val p.Q (p.moment t l)) (val p.Q (p.rate t l)))) :
    Embeds (p.stop+1) p.n :=
  Refined.criterion (e.data hp he) (fees hp) (SpectralFixed.widths p.start e.q)
    (e.widths_ok he) (e.space he) (e.initial hp he) (start_empty hp h0 hplain) (e.cost_bound hp he)
    (fun t l => val p.Q (p.rate t l)) grids (actual_budget hp hm)

end
end TreeAudit.PlanFixed.Program

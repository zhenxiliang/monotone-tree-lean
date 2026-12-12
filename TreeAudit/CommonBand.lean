import TreeAudit.ReverseRows
/-! A single terminal scalar envelope for all preceding single-column
targets. Distances v from each respective deadline are aligned. -/
namespace TreeAudit.CommonBand
open Finset hiding val
open Route Refined PlanFixed PsiFixed FixedLine FeeFixed

def term (p : Program) (e : ExternalInit p) (T v : ℕ) :=
  scaledMul p.Q (Reverse.mult p T (T-v))
    (min (Reverse.direct p T (T-v)) (p.Q+e.D (T-v)))

def coeff (p : Program) (e : ExternalInit p) (T U : ℕ) : ℕ → ℕ
  | 0 => U
  | v+1 =>
    let x := coeff p e T U v
    max x (poly p.Q x (term p e T (v+1)) (v+2))

def row (p : Program) (e : ExternalInit p) (T U F i : ℕ) : Bool :=
  if i<p.start then true else decide (
    p.slack i = 0 ∧ p.last i ≤ 1 ∧ p.repair i = false ∧
    (i<T → e.D i ≤ e.D (i+1)) ∧
    (p.last i = 1 → p.moment i 1=U ∧ F≤p.rate i 1))

def check (p : Program) (e : ExternalInit p) (T U F : ℕ) :=
  decide (p.start<T ∧ T<p.stop ∧ coeff p e T U (T-p.start-1) ≤ F) &&
    HallFixed.all (row p e T U F) (T+1)

noncomputable section
variable {p : Program} {e : ExternalInit p} {i t T U F r v : ℕ}

theorem data_of (ok : check p e T U F=true) (lo : p.start ≤ i) (hi : i ≤ T) :
    p.slack i = 0 ∧ p.last i ≤ 1 ∧ p.repair i = false ∧
    (i<T → e.D i ≤ e.D (i+1)) ∧
    (p.last i = 1 → p.moment i 1=U ∧ F≤p.rate i 1) := by
  have h := HallFixed.all_spec _ _ (Bool.and_eq_true _ _ |>.mp ok).2 i (Nat.lt_succ_of_le hi)
  rwa [row,if_neg (not_lt.mpr lo),decide_eq_true_eq] at h

theorem height (ok : check p e T U F=true) : T < p.stop :=
  (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1).2.1

theorem D_mono (ok : check p e T U F=true) (lo : p.start ≤ i)
    (le : i ≤ r) (hi : r ≤ T) : e.D i ≤ e.D r := by
  induction r, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    exact (ih (by omega)).trans ((data_of ok (lo.trans hj) (by omega)).2.2.2.1 hi)

theorem step (hp : p.checked=true) (lo : p.start ≤ i) (le : i ≤ r) (hi : r<p.stop) :
    0 ≤ PrefixBridge.stepCap p.n p.stop p.ell i ∧
    PrefixBridge.stepCap p.n p.stop p.ell i ≤ PrefixBridge.stepCap p.n p.stop p.ell r := by
  let a := Program.validPlan hp
  let s := (p.ell:ℝ)*(p.n-p.stop:ℕ)/(((p.n-p.stop:ℕ):ℝ)+p.ell)
  have nn : 0≤s := by unfold s;positivity
  have u (k) (h₁ : p.start ≤ k) (h₂ : k < p.stop) :
      0 < ((p.n-k:ℕ):ℝ)-s := by
    rw [show ((p.n-k:ℕ):ℝ)-s=(p.roomN k:ℝ)/p.roomD from (Program.room_exact a h₂.le).symm]
    exact div_pos (Nat.cast_pos.mpr (Program.roomN_pos a h₁ h₂)) (Nat.cast_pos.mpr (Program.roomD_pos a))
  have h1 := u _ lo (le.trans_lt hi)
  have h2 := u _ (lo.trans le) hi
  have hr : ((p.n-r:ℕ):ℝ) ≤ (p.n-i:ℕ) := Nat.cast_le.mpr (by omega)
  exact ⟨div_nonneg (Nat.cast_nonneg _) h1.le, (div_le_div_iff₀ h1 h2).mpr
    (by linarith only [mul_le_mul_of_nonneg_right hr nn])⟩

theorem direct (hp : p.checked=true) (lo : p.start ≤ i) (le : i ≤ r) (hi : r+v ≤ p.stop) :
    PrefixBridge.productCap p.n p.stop p.ell i v ≤ PrefixBridge.productCap p.n p.stop p.ell r v := by
  have h (k) (hk : k ∈ range v) := step (i:=i+k) (r:=r+k) hp
    (by omega) (by omega) (by rw [mem_range] at hk;omega)
  exact prod_le_prod (fun k hk => (h k hk).1) (fun k hk => (h k hk).2)

theorem amp (hp : p.checked=true) (ok : check p e T U F=true)
    (lo : p.start ≤ i) (hi : i<T) :
    ((Program.plan (Program.validPlan hp)).rule i).amp = 1 := by
  apply Rule.amp_zero
  have h := (Program.rule_spec (Program.validPlan hp) lo (hi.trans (height ok))).2.1
  rw [(data_of ok lo hi.le).1,Nat.cast_zero,zero_div] at h
  exact h

theorem scale (hp : p.checked=true) (ok : check p e T U F=true)
    (lo : p.start ≤ i) (le : i ≤ r) (hi : r+v ≤ T) :
    Route.scale (Program.plan (Program.validPlan hp)) i v ≤
      Route.scale (Program.plan (Program.validPlan hp)) r v := by
  let a := Program.plan (Program.validPlan hp)
  have eq (j : ℕ) (hj : i ≤ j) (hh : j ≤ r) :
      (∏ k ∈ range v, 2*(a.rule (j+k)).amp) = (2:ℝ)^v := by
    have point (k) (hk : k ∈ range v) : 2 * (a.rule (j+k)).amp = 2 := by
      rw [mem_range] at hk
      rw [show (a.rule (j+k)).amp=1 from amp hp ok (by omega) (by omega),mul_one]
    rw [prod_congr rfl point,prod_const,card_range]
  have tn : T ≤ p.n := by
    have := height ok;have := (Program.header (Program.validPlan hp)).2.2.1;omega
  unfold Route.scale
  rw [eq i le_rfl le,eq r le le_rfl]
  exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Nat.cast_le.mpr (Nat.choose_le_choose v (by omega)))
end
end TreeAudit.CommonBand

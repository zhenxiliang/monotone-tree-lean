import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace TreeAudit.Clipping
open Finset

/-! The cutoff witness in A6. All quantities are real except cardinalities. -/
noncomputable section
variable {ι : Type*}

def loss (A y : ℝ) : ℝ := if A < y then 1 - A/y else 0

def rank (k last R : ℕ) : ℕ := if k = last then max last R else k

def threshold (A r : ℝ) (k last R : ℕ) : ℝ :=
  A * (rank k last R : ℝ) / ((rank k last R : ℝ) - r)

/-- A positive fractional selection of total weight at most m is
dominated by the top m elements. The exchange proof allows ties. -/
theorem weightedTop (S : Finset ι) (f w : ι → ℝ) {m : ℕ}
    (hm : 0 < m) (hmS : m ≤ S.card)
    (hf : ∀ i ∈ S, 0 ≤ f i)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    (hbudget : ∑ i ∈ S, w i ≤ (m : ℝ)) :
    ∃ T ⊆ S, T.card = m ∧ ∑ i ∈ S, w i * f i ≤ ∑ i ∈ T, f i := by
  classical
  obtain ⟨T,hT,hmax⟩ := exists_max_image _ (fun T : Finset ι => ∑ i ∈ T, f i)
    (powersetCard_nonempty.mpr hmS)
  obtain ⟨ht,htm⟩ := mem_powersetCard.mp hT
  obtain ⟨x,hx,hmin⟩ := exists_min_image T f (card_pos.mp (htm.symm ▸ hm))
  have hsmall : ∀ y ∈ S \ T, f y ≤ f x := by
    intro y hy
    obtain ⟨hys,hyt⟩ := mem_sdiff.mp hy
    have hnot : y ∉ T.erase x := fun h => hyt (mem_of_mem_erase h)
    have hset : insert y (T.erase x) ∈ S.powersetCard m := by
      refine mem_powersetCard.mpr ⟨insert_subset_iff.mpr
        ⟨hys,(erase_subset x T).trans ht⟩,?_⟩
      rw [card_insert_of_not_mem hnot,card_erase_of_mem hx,htm]
      omega
    have p : ∑ i ∈ insert y (T.erase x), f i ≤ ∑ i ∈ T, f i := hmax _ hset
    rw [sum_insert hnot,sum_erase_eq_sub hx] at p
    linarith
  have hleft : ∑ y ∈ S \ T, w y * f y ≤ (∑ y ∈ S \ T, w y) * f x := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hsmall i hi)
      (hw i (mem_sdiff.mp hi).1).1
  have hmass : ∑ i ∈ S \ T, w i ≤ ∑ i ∈ T, (1-w i) := by
    rw [sum_sdiff_eq_sub ht,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,htm]
    exact sub_le_sub hbudget le_rfl
  have hright : (∑ i ∈ T, (1-w i)) * f x ≤ ∑ i ∈ T, (1-w i)*f i := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin i hi)
      (sub_nonneg.mpr (hw i (ht hi)).2)
  have h := hleft.trans ((mul_le_mul_of_nonneg_right hmass (hf x (ht hx))).trans hright)
  simp only [sum_sdiff_eq_sub ht,sub_mul,one_mul,sum_sub_distrib] at h
  exact ⟨T,ht,htm,by linarith⟩

/-- Restrict to the positive deficits before taking the top R columns. -/
theorem positiveLoss (S : Finset ι) (Y w : ι → ℝ) {A r : ℝ} {R : ℕ}
    (hA : 0 < A) (hr : 0 ≤ r) (hR : r < (R : ℝ))
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    (hbudget : ∑ i ∈ S, w i ≤ (R : ℝ))
    (hfail : r < ∑ i ∈ S, w i * loss A (Y i)) :
    ∃ T ⊆ S, T.card ≤ R ∧ (∀ i ∈ T, A < Y i) ∧ r < ∑ i ∈ T, loss A (Y i) := by
  let D := S.filter (fun i => A < Y i)
  have hD : D ⊆ S := filter_subset _ _
  have hy (i) (hi : i ∈ D) : A < Y i := (mem_filter.mp hi).2
  have hd (i) (hi : i ∈ D) : 0 ≤ loss A (Y i) := by
    rw [loss,if_pos (hy i hi)]
    exact sub_nonneg.mpr (div_le_one (hA.trans (hy i hi)) |>.mpr (hy i hi).le)
  have hval : r < ∑ i ∈ D, w i * loss A (Y i) := by
    unfold D
    rw [sum_filter_of_ne]
    · exact hfail
    · intro i _ hi
      by_contra hn
      simp [loss,hn] at hi
  rcases le_total D.card R with h|h
  · refine ⟨D,hD,h,hy,hval.trans_le (sum_le_sum ?_)⟩
    intro i hi
    exact mul_le_of_le_one_left (hd i hi) (hw i (hD hi)).2
  · have hsum : ∑ i ∈ D, w i ≤ (R : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg hD (fun i hi _ => (hw i hi).1)).trans hbudget
    have hr0 : 0 < R := by exact_mod_cast hr.trans_lt hR
    obtain ⟨T,ht,hc,hbound⟩ := weightedTop D (fun i => loss A (Y i)) w hr0 h hd
      (fun i hi => hw i (hD hi)) hsum
    exact ⟨T,ht.trans hD,hc.le,fun i hi => hy i (ht hi),hval.trans_le hbound⟩


/-- Harmonic mean estimate on a nonempty positive-deficit family. -/
theorem meanLoss (T : Finset ι) (Y : ι → ℝ) {A r : ℝ}
    (hA : 0 < A) (hr : 0 ≤ r) (hy : ∀ i ∈ T, A < Y i)
    (hs : r < ∑ i ∈ T, loss A (Y i)) :
    r < (T.card : ℝ) ∧
      A * T.card / ((T.card : ℝ) - r) < (∑ i ∈ T, Y i) / (T.card : ℝ) := by
  have hp : ∀ i ∈ T, 0 < Y i := fun i hi => hA.trans (hy i hi)
  have hc : r < (T.card : ℝ) := by
    have z : (∑ i ∈ T, loss A (Y i)) ≤ ∑ _i ∈ T, (1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [loss,if_pos (hy i hi)]
      exact sub_le_self _ (div_nonneg hA.le (hp i hi).le)
    simpa using hs.trans_le z
  have hpos := hr.trans_lt hc
  have hT : T.Nonempty := card_pos.mp (by exact_mod_cast hpos)
  have hden := sum_pos hp hT
  have hz : (∑ i ∈ T, loss A (Y i)) =
      (T.card : ℝ) - A * (∑ i ∈ T, 1 / Y i) := by
    calc
      _ = ∑ i ∈ T, (1 - A*(1/Y i)) := by
        refine sum_congr rfl fun i hi => ?_
        rw [loss,if_pos (hy i hi),mul_one_div]
      _ = _ := by rw [sum_sub_distrib,← mul_sum];simp
  rw [hz] at hs
  have hcs := sq_sum_div_le_sum_sq_div T (fun _ => (1 : ℝ)) hp
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  have hscale := mul_le_mul_of_nonneg_left hcs hA.le
  rw [← mul_div_assoc] at hscale
  have key : A * (T.card : ℝ)^2 / ∑ i ∈ T, Y i < (T.card : ℝ) - r := by
    linarith only [hscale,hs]
  have final := (div_lt_iff₀ hden).mp key
  refine ⟨hc,(div_lt_div_iff₀ (sub_pos.mpr hc) hpos).mpr ?_⟩
  linarith only [final]

/-- Keep exactly m columns while not decreasing the ordinary mean. -/
theorem smaller (T : Finset ι) (Y : ι → ℝ) {m : ℕ}
    (hm : 0 < m) (ht : m ≤ T.card) (hy : ∀ i ∈ T, 0 ≤ Y i) :
    ∃ R ⊆ T, R.card = m ∧
      (∑ i ∈ T, Y i) / (T.card : ℝ) ≤ (∑ i ∈ R, Y i) / (R.card : ℝ) := by
  have hp : 0 < (T.card : ℝ) := by exact_mod_cast hm.trans_le ht
  have hp' : 0 < (m : ℝ) := by exact_mod_cast hm
  let w := (m : ℝ) / (T.card : ℝ)
  have hw : 0 ≤ w ∧ w ≤ 1 :=
    ⟨div_nonneg hp'.le hp.le,(div_le_one hp).mpr (by exact_mod_cast ht)⟩
  have hsum : (∑ _i ∈ T, w) ≤ (m : ℝ) := by
    rw [sum_const,nsmul_eq_mul]
    unfold w
    exact le_of_eq (mul_div_cancel₀ _ hp.ne')
  obtain ⟨R,hR,hc,hb⟩ := weightedTop T Y (fun _ => w) hm ht hy (fun _ _ => hw) hsum
  rw [← mul_sum] at hb
  unfold w at hb
  rw [div_mul_eq_mul_div] at hb
  refine ⟨R,hR,hc,?_⟩
  rw [hc,div_le_div_iff₀ hp hp']
  simpa only [mul_comm (∑ i ∈ T, Y i) (m : ℝ)] using (div_le_iff₀ hp).mp hb

/-- A6, including the exceptional last threshold computed with max(last,R). -/
theorem witness (S : Finset ι) (Y w : ι → ℝ) {A r : ℝ} {R last : ℕ}
    (hA : 0 < A) (hr : 0 ≤ r) (hR : r < (R : ℝ)) (hlast : r < (last : ℝ))
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    (hbudget : ∑ i ∈ S, w i ≤ (R : ℝ))
    (hfail : r < ∑ i ∈ S, w i * loss A (Y i)) :
    ∃ T ⊆ S, ⌊r⌋₊+1 ≤ T.card ∧ T.card ≤ last ∧ (∀ i ∈ T, A < Y i) ∧
      threshold A r T.card last R < (∑ i ∈ T, Y i) / (T.card : ℝ) := by
  obtain ⟨D,hD,hDR,hY,hval⟩ := positiveLoss S Y w hA hr hR hw hbudget hfail
  obtain ⟨hDr,havg⟩ := meanLoss D Y hA hr hY hval
  rcases lt_or_ge D.card last with hsmall|hlarge
  · refine ⟨D,hD,(Nat.floor_lt hr).mpr hDr,hsmall.le,hY,?_⟩
    simpa only [threshold,rank,if_neg hsmall.ne] using havg
  · have hm : 0 < last := by exact_mod_cast hr.trans_lt hlast
    obtain ⟨T,hT,hc,hmu⟩ := smaller D Y hm hlarge
      (fun i hi => (hA.trans (hY i hi)).le)
    refine ⟨T,hT.trans hD,?_,hc.le,fun i hi => hY i (hT hi),?_⟩
    · rw [hc]; exact (Nat.floor_lt hr).mpr hlast
    have hdim : (D.card : ℝ) ≤ (R : ℝ) := by exact_mod_cast hDR
    have hth : threshold A r T.card last R ≤ A * D.card / ((D.card : ℝ) - r) := by
      rw [threshold,rank,if_pos hc,max_eq_right (hlarge.trans hDR)]
      apply (div_le_div_iff₀ (sub_pos.mpr hR) (sub_pos.mpr hDr)).mpr
      have h := mul_le_mul_of_nonneg_left hdim (mul_nonneg hA.le hr)
      linarith only [h]
    exact (hth.trans_lt havg).trans_le hmu


/-- Exact clipping factor for column Y. A zero column keeps its zero edges. -/
def factor (A y : ℝ) : ℝ := if y = 0 then 1 else min 1 (A/y)

theorem factor_eq_loss {A y : ℝ} (hA : 0 < A) (hy : 0 ≤ y) :
    factor A y = 1 - loss A y := by
  by_cases h : y = 0
  · simp only [factor,loss,h,if_true,if_neg (not_lt.mpr hA.le),sub_zero]
  have hy' := lt_of_le_of_ne hy (Ne.symm h)
  rcases lt_or_ge A y with h'|h'
  · rw [factor,loss,if_neg h,if_pos h',min_eq_right ((div_le_one hy').mpr h'.le)]
    ring
  · rw [factor,loss,if_neg h,if_neg (not_lt.mpr h'),min_eq_left ((one_le_div hy').mpr h')]
    ring

/-- An insufficient clipped row implies an actual A6 column-group witness.
Here d = g - λ and γ = d/(d-r). The ceiling is taken only on d. -/
theorem row_witness (S : Finset ι) (Y P : ι → ℝ) {A r d : ℝ} {last : ℕ}
    (hA : 0 < A) (hr : 0 ≤ r) (hd : r < d) (hlast : r < (last : ℝ))
    (hy : ∀ i ∈ S, 0 ≤ Y i)
    (hp : ∀ i ∈ S, 0 ≤ P i ∧ P i ≤ 1/d)
    (hn : ∑ i ∈ S, P i = 1)
    (hshort : ∑ i ∈ S, 2*(d/(d-r))*P i*factor A (Y i) < 2) :
    ∃ T ⊆ S, ⌊r⌋₊+1 ≤ T.card ∧ T.card ≤ last ∧ (∀ i ∈ T, A < Y i) ∧
      threshold A r T.card last ⌈d⌉₊ < (∑ i ∈ T, Y i) / (T.card : ℝ) := by
  have hd0 : 0 < d := hr.trans_lt hd
  have hceil : d ≤ (⌈d⌉₊ : ℝ) := Nat.le_ceil d
  refine witness S Y (fun i => d*P i) hA hr (hd.trans_le hceil) hlast ?_ ?_ ?_
  · intro i hi
    exact ⟨mul_nonneg hd0.le (hp i hi).1, by
      simpa only [mul_comm] using (le_div_iff₀ hd0).mp (hp i hi).2⟩
  · rw [← mul_sum,hn,mul_one]; exact hceil
  · have eq : (∑ i ∈ S, 2*(d/(d-r))*P i*factor A (Y i)) =
        (2*d*(∑ i ∈ S, P i) - 2*∑ i ∈ S, d*P i*loss A (Y i)) / (d-r) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      conv_rhs => rw [div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [factor_eq_loss hA (hy i hi)]
      ring
    rw [eq,hn,div_lt_iff₀ (sub_pos.mpr hd)] at hshort
    linarith only [hshort]

end
end TreeAudit.Clipping
